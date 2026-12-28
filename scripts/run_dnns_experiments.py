"""Reproducible empirical evaluation suite for DNNS (Section ``sec:experiments``).

Runs three complementary experiments backing ``newparts/experiments.tex`` and
``figures/pdp/exp_peeling.tex``:

1. **Scaling & trade-off curves on clustered correlated-far binary datasets**
   (``n in {400, 800, 1600, 3200, 6400}``, ``d = 240``, ``K = 4`` clusters):
   compares 1-point ``L2^2``-ball peeling with tuned local tilts, 1-point
   ``L2^2``-ball peeling with zero-knowledge universal ``M``-capped Sanov KL
   filters (Theorem ``thm:kl-peeling``), data-independent LSF
   (Theorem ``thm:score-upper``), and affine-centered data-independent
   Spherical LSF.  Records recall, mean/median candidate checks, space
   expansion, empirical log-log slopes ``hat{rho}_q`` and ``hat{rho}_u``, and a
   full prefix-tree recall-vs-checks Pareto sweep at ``n = 3200``.
2. **Beyond metrics (zero-knowledge Universal Sanov peeling)** at ``n = 1600``:
   (a) inverted clustered binary channel (``Q = 1 - U`` on active coordinates),
   (b) asymmetric alphabets ``|U| = 4, |Q| = 3``,
   (c) asymmetric non-metric discrete KL-divergence cost (``|U| = |Q| = 4``),
   (d) continuous clustered Gaussians via ``B = 4`` query-oblivious empirical
       quantile lifting (Lemma ``lem:quantization-lifting``).
3. **Certified primal-dual filter design, convexification, and GapSS frontier
   cross-certification** (``PracticalPDPSolver``, ``DataDependentPDPSolver``,
   and ``verify_gapss_table.verify_all``).

Saves all structured outputs to ``scripts/data/dnns_experiments.json``.
"""

from __future__ import annotations

import json
import math
from pathlib import Path
import sys
import time
from typing import Callable, Dict, List, Optional, Sequence, Tuple

import numpy as np
from scipy.stats import norm

SCRIPT_DIR = Path(__file__).resolve().parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

from kl_ball_peeling import (  # noqa: E402
    DataIndependentLSFIndex,
    KLBallPeelingIndex,
    PeelingOptions,
    make_clustered_asymmetric_dataset,
    make_clustered_binary_dataset,
    make_clustered_continuous_dataset,
)
from practical_pdp_solver import (  # noqa: E402
    Array,
    DataDependentPDPSolver,
    PracticalPDPSolver,
    SolverOptions,
    balance_joint,
    gaussian_grid,
    gaussian_quantile_grid,
    make_binary_correlation,
)
import verify_gapss_table as vgt  # noqa: E402


# ---------------------------------------------------------------------------
# Fair Data-Independent Spherical LSF baseline (affine-centered on S^{d-1})
# ---------------------------------------------------------------------------


def _bivariate_tail_prob(rho: float, z_u: float, z_q: float, n_mc: int = 8000) -> float:
    """Deterministic Monte-Carlo estimate of Pr[X >= z_u, Y >= z_q] for Corr(X,Y)=rho."""
    rng = np.random.default_rng(2026)
    rho_c = float(np.clip(rho, -0.9999, 0.9999))
    x = rng.standard_normal(n_mc)
    y = rho_c * x + math.sqrt(max(0.0, 1.0 - rho_c * rho_c)) * rng.standard_normal(n_mc)
    return float(np.mean((x >= z_u) & (y >= z_q)))


class SphericalLSFIndex:
    """Data-independent branching-tree Spherical LSF on affine-centered vectors.

    Centers database points by their empirical coordinate-wise mean, projects
    onto ``S^{d-1}``, and builds ``n_trees`` random Gaussian spherical-cap
    trees matching the ``gamma_0``, ``leaf_size``, and ``max_depth`` settings
    of ``DataIndependentLSFIndex`` and ``KLBallPeelingIndex``.
    """

    def __init__(
        self,
        data: Array,
        close_corr: float,
        n_trees: int = 12,
        leaf_size: int = 16,
        gamma_0: float = 0.20,
        survival_multiplier: float = 1.6,
        max_filters_per_node: int = 20,
        max_depth: int = 16,
        seed: int = 0,
    ) -> None:
        raw = np.asarray(data, dtype=float)
        self.n, self.d = raw.shape
        self.leaf_size = leaf_size
        self.gamma_0 = gamma_0
        self.max_depth = max_depth
        self.rng = np.random.default_rng(seed)

        # Query-oblivious affine centering onto S^{d-1}.
        self.center = raw.mean(axis=0)
        centered = raw - self.center[None, :]
        norms = np.linalg.norm(centered, axis=1, keepdims=True)
        norms = np.where(norms > 1e-12, norms, 1.0)
        self.unit_data = centered / norms

        # Balanced spherical cap threshold z = Phi^{-1}(1 - gamma_0).
        self.z_thr = float(norm.isf(gamma_0))
        self.tau = self.z_thr / math.sqrt(self.d)
        p1 = max(0.02, _bivariate_tail_prob(close_corr, self.z_thr, self.z_thr))
        self.n_filt = max(
            2, min(max_filters_per_node, int(math.ceil(survival_multiplier / p1)))
        )

        start = time.perf_counter()
        all_idx = np.arange(self.n, dtype=np.intp)
        self.trees = [self._build(all_idx, 0) for _ in range(n_trees)]
        self.build_seconds = time.perf_counter() - start

    def _build(self, indices: Array, depth: int) -> Dict[str, object]:
        if indices.size <= self.leaf_size or depth >= self.max_depth:
            return {"leaf": True, "indices": indices}
        sub = self.unit_data[indices]
        g = self.rng.standard_normal((self.n_filt, self.d))
        g /= np.maximum(np.linalg.norm(g, axis=1, keepdims=True), 1e-12)
        proj = sub @ g.T  # (n_cur, n_filt)
        cap = int(0.85 * indices.size)
        vecs = []
        children = []
        for r in range(self.n_filt):
            ok = proj[:, r] >= self.tau
            cnt = int(ok.sum())
            if 0 < cnt <= cap:
                vecs.append(g[r])
                children.append(self._build(indices[ok], depth + 1))
        if not children:
            return {"leaf": True, "indices": indices}
        return {"leaf": False, "vecs": np.asarray(vecs, dtype=float), "children": children}

    def _normalize_query(self, q: Array) -> Array:
        q_c = np.asarray(q, dtype=float) - self.center
        nrm = float(np.linalg.norm(q_c))
        return q_c / nrm if nrm > 1e-12 else np.zeros(self.d, dtype=float)

    def query(
        self,
        q: Array,
        is_close_fn: Callable[[int, Array], bool],
        max_trees: Optional[int] = None,
    ) -> Tuple[Optional[int], Dict[str, int]]:
        q_u = self._normalize_query(q)
        checked: set[int] = set()
        stats = {"candidate_checks": 0, "filter_evals": 0}
        trees = self.trees if max_trees is None else self.trees[:max_trees]

        def _visit(node: Dict[str, object]) -> Optional[int]:
            if bool(node["leaf"]):
                for idx in node["indices"]:
                    idx_int = int(idx)
                    if idx_int in checked:
                        continue
                    checked.add(idx_int)
                    stats["candidate_checks"] += 1
                    if is_close_fn(idx_int, self.unit_data[idx_int]):
                        return idx_int
                return None
            vecs = node["vecs"]
            scores = vecs @ q_u
            stats["filter_evals"] += int(scores.size)
            for s_val, child in zip(scores, node["children"]):
                if float(s_val) >= self.tau:
                    hit = _visit(child)
                    if hit is not None:
                        return hit
            return None

        for t in trees:
            hit = _visit(t)
            if hit is not None:
                return hit, stats
        return None, stats

    def tree_stats(self, max_trees: Optional[int] = None) -> Dict[str, float]:
        trees = self.trees if max_trees is None else self.trees[:max_trees]
        leaves = refs = 0

        def _walk(node: Dict[str, object]) -> None:
            nonlocal leaves, refs
            if bool(node["leaf"]):
                leaves += 1
                refs += int(node["indices"].size)
            else:
                for ch in node["children"]:
                    _walk(ch)

        for t in trees:
            _walk(t)
        return {
            "n_trees": float(len(trees)),
            "leaf_nodes": float(leaves),
            "space_refs": float(refs),
            "space_expansion": float(refs) / max(1, self.n),
            "build_seconds": float(self.build_seconds),
        }


# ---------------------------------------------------------------------------
# Generic helpers for space accounting, querying, and prefix sweeps
# ---------------------------------------------------------------------------


def _count_dict_tree_refs(trees: Sequence[Dict[str, object]], n: int) -> Dict[str, float]:
    leaves = refs = 0

    def _walk(node: Dict[str, object]) -> None:
        nonlocal leaves, refs
        if bool(node["leaf"]):
            leaves += 1
            refs += int(node["indices"].size)
        else:
            for ch in node["children"]:
                _walk(ch)

    for t in trees:
        _walk(t)
    return {
        "n_trees": float(len(trees)),
        "leaf_nodes": float(leaves),
        "space_refs": float(refs),
        "space_expansion": float(refs) / max(1, n),
    }


def _evaluate_index(
    index: object,
    queries: Array,
    targets: Array,
    n_points: int,
    max_trees: Optional[int] = None,
) -> Dict[str, float]:
    """Evaluate an index on ``(queries, targets)`` using its first ``max_trees`` trees."""
    orig_trees = index.trees  # type: ignore[attr-defined]
    if max_trees is not None:
        index.trees = orig_trees[:max_trees]  # type: ignore[attr-defined]
    try:
        hits = 0
        checks: List[int] = []
        evals: List[int] = []
        t0 = time.perf_counter()
        for q, tgt in zip(queries, targets):
            tgt_int = int(tgt)
            found, st = index.query(q, lambda idx, _u, t=tgt_int: idx == t)  # type: ignore[attr-defined]
            hits += int(found == tgt_int)
            checks.append(int(st["candidate_checks"]))
            evals.append(int(st["filter_evals"]))
        q_sec = time.perf_counter() - t0

        if hasattr(index, "tree_stats"):
            ts = index.tree_stats()  # type: ignore[attr-defined]
        else:
            ts = _count_dict_tree_refs(index.trees, n_points)  # type: ignore[attr-defined]
            ts["build_seconds"] = float(getattr(index, "build_seconds", 0.0))
    finally:
        index.trees = orig_trees  # type: ignore[attr-defined]

    arr_c = np.asarray(checks, dtype=float)
    return {
        "n": int(n_points),
        "n_trees": int(ts["n_trees"]),
        "recall": float(hits / len(queries)),
        "mean_checks": float(arr_c.mean()),
        "median_checks": float(np.median(arr_c)),
        "p90_checks": float(np.quantile(arr_c, 0.90)),
        "frac_scanned": float(arr_c.mean() / n_points),
        "mean_filter_evals": float(np.mean(evals)),
        "space_expansion": float(ts["space_expansion"]),
        "peel_nodes": float(ts.get("peel_nodes", 0.0)),
        "lsf_nodes": float(ts.get("lsf_nodes", 0.0)),
        "query_ms": float(1e3 * q_sec / len(queries)),
        "build_seconds": float(ts.get("build_seconds", 0.0)),
    }


def _fit_power_law(xs: Sequence[float], ys: Sequence[float]) -> float:
    """Fit slope b in log(y) = a + b log(x) by ordinary least squares."""
    lx = np.log(np.asarray(xs, dtype=float))
    ly = np.log(np.maximum(np.asarray(ys, dtype=float), 1e-12))
    slope, _ = np.polyfit(lx, ly, 1)
    return float(slope)


def _empirical_global_tables(
    data: Array,
    queries: Array,
    targets: Array,
    labels: Array,
    alphabet_u: int,
    alphabet_q: int,
) -> Tuple[Array, Array, Array]:
    """Estimate clean global close, same-cluster far, and independent far joint laws."""
    n, d = data.shape
    c_tab = np.zeros((alphabet_u, alphabet_q), dtype=float)
    f_same = np.zeros((alphabet_u, alphabet_q), dtype=float)
    rng = np.random.default_rng(777)
    for q, tgt in zip(queries, targets):
        u_close = data[int(tgt)]
        np.add.at(c_tab, (u_close, q), 1.0)
        same_idx = np.nonzero(labels == labels[int(tgt)])[0]
        same_idx = same_idx[same_idx != int(tgt)]
        pick = rng.choice(same_idx, size=min(10, same_idx.size), replace=False)
        for j in pick:
            np.add.at(f_same, (data[int(j)], q), 1.0)

    c_tab = (c_tab + 0.5) / float(c_tab.sum() + 0.5 * c_tab.size)
    f_same = (f_same + 0.5) / float(f_same.sum() + 0.5 * f_same.size)
    pu = 0.5 * (c_tab.sum(axis=1) + f_same.sum(axis=1))
    pq = 0.5 * (c_tab.sum(axis=0) + f_same.sum(axis=0))
    pu /= pu.sum()
    pq /= pq.sum()
    p_close = balance_joint(c_tab, pu, pq)
    p_far_same = balance_joint(f_same, pu, pq)
    p_far_ind = np.outer(pu, pq)
    return p_close, p_far_same, p_far_ind


# ---------------------------------------------------------------------------
# Extra Beyond-Metrics dataset: asymmetric non-metric discrete KL cost
# ---------------------------------------------------------------------------


def make_clustered_kl_cost_dataset(
    n_points: int = 1600,
    d: int = 240,
    n_clusters: int = 4,
    active_frac: float = 0.45,
    beta_temp: float = 3.2,
    n_queries: int = 80,
    seed: int = 13,
) -> Dict[str, object]:
    """Clustered 4-symbol dataset under asymmetric non-metric Bernoulli-KL cost.

    Each symbol ``s in {0, 1, 2, 3}`` represents ``Bern(p_s)`` with asymmetric
    probabilities ``p = (0.04, 0.22, 0.58, 0.88)``.  The additive coordinate
    cost is ``c(u, q) = d_KL(Bern(p_q) || Bern(p_u))``, which is asymmetric
    (``c(0, 3) = 2.473 != 1.872 = c(3, 0)``) and violates the triangle
    inequality (``c(0, 1) + c(1, 3) = 1.155 < 2.473 = c(0, 3)``).
    """
    probs = np.array([0.04, 0.22, 0.58, 0.88], dtype=float)
    cost = np.zeros((4, 4), dtype=float)
    for a in range(4):
        for b in range(4):
            cost[a, b] = probs[b] * math.log(probs[b] / probs[a]) + (
                1.0 - probs[b]
            ) * math.log((1.0 - probs[b]) / (1.0 - probs[a]))

    # Gibbs conditional P(Q=b | U=a) proportional to exp(-beta_temp * c(a, b)).
    trans = np.exp(-beta_temp * cost)
    trans /= trans.sum(axis=1, keepdims=True)

    rng = np.random.default_rng(seed)
    core_len = max(8, int(round(0.20 * d)))
    active_len = max(16, int(round(active_frac * d)))
    data = np.zeros((n_points, d), dtype=np.intp)
    labels = np.repeat(np.arange(n_clusters), (n_points + n_clusters - 1) // n_clusters)[:n_points]
    rng.shuffle(labels)

    perm = rng.permutation(d)
    cluster_actives: List[Array] = []
    for c in range(n_clusters):
        shift = (c * (d // n_clusters)) % d
        rolled = np.roll(perm, shift)
        core_cols = rolled[:core_len]
        act_cols = rolled[core_len : core_len + active_len]
        cluster_actives.append(act_cols)
        idx = np.nonzero(labels == c)[0]
        # Each cluster has a distinct non-zero core symbol + uniform active block.
        data[np.ix_(idx, core_cols)] = (c % 3) + 1
        data[np.ix_(idx, act_cols)] = rng.integers(0, 4, size=(idx.size, active_len))

    q_targets = rng.choice(n_points, size=n_queries, replace=False)
    queries = np.zeros((n_queries, d), dtype=np.intp)
    close_costs: List[float] = []
    min_far_costs: List[float] = []
    cdf = np.cumsum(trans, axis=1)
    for qi, target in enumerate(q_targets):
        c = int(labels[target])
        u = data[target]
        q = u.copy()
        act_cols = cluster_actives[c]
        u_act = u[act_cols]
        draws = rng.random(act_cols.size)
        q_act = np.sum(draws[:, None] > cdf[u_act], axis=1)
        q[act_cols] = np.minimum(q_act, 3)
        queries[qi] = q

        all_c = cost[data, q[None, :]].mean(axis=1)
        close_costs.append(float(all_c[int(target)]))
        all_c[int(target)] = float("inf")
        min_far_costs.append(float(np.min(all_c)))

    return {
        "data": data,
        "labels": labels,
        "queries": queries,
        "targets": q_targets,
        "probs": probs,
        "cost_matrix": cost,
        "max_close_cost": float(max(close_costs)),
        "mean_close_cost": float(np.mean(close_costs)),
        "min_far_cost": float(min(min_far_costs)),
        "mean_min_far_cost": float(np.mean(min_far_costs)),
    }


# ---------------------------------------------------------------------------
# Experiment 1: Scaling with n + Recall-vs-Checks sweep at n = 3200
# ---------------------------------------------------------------------------


def run_experiment_1() -> Dict[str, object]:
    print("\n=== Experiment 1: Scaling & Trade-offs on Clustered Binary Data ===")
    ns = [400, 800, 1600, 3200, 6400]
    d = 240
    n_queries = 80
    n_trees_scale = 12

    scaling: Dict[str, List[Dict[str, float]]] = {
        "dd_tuned": [],
        "dd_sanov": [],
        "di_lsf": [],
        "di_spherical": [],
    }

    for n in ns:
        ds = make_clustered_binary_dataset(
            n_points=n,
            d=d,
            n_clusters=4,
            active_frac=0.40,
            p_active=0.25,
            close_flip=0.15,
            n_queries=n_queries,
            seed=100 + n,
        )
        X, queries, targets = ds["data"], ds["queries"], ds["targets"]
        w_g = float(ds["w_global"])
        alpha_sph = (float(ds["p_close_11"]) - w_g * w_g) / (w_g * (1.0 - w_g))

        p_opts = PeelingOptions(
            n_trees=n_trees_scale,
            leaf_size=16,
            eta_drop=0.06,
            beta_prime=0.08,
            peel_trials=28,
            universal_mode="sanov",
            seed=7,
        )

        idx_tuned = KLBallPeelingIndex(
            X, 2, 2, local_close_fn=ds["local_close_fn"], options=p_opts
        )
        idx_sanov = KLBallPeelingIndex(X, 2, 2, local_close_fn=None, options=p_opts)
        idx_di = DataIndependentLSFIndex(
            X,
            [ds["global_close"]],
            [ds["global_far_same"], ds["global_far_ind"]],
            n_trees=n_trees_scale,
            leaf_size=16,
            seed=7,
        )
        idx_sph = SphericalLSFIndex(
            X,
            close_corr=alpha_sph,
            n_trees=n_trees_scale,
            leaf_size=16,
            seed=7,
        )

        for key, idx in [
            ("dd_tuned", idx_tuned),
            ("dd_sanov", idx_sanov),
            ("di_lsf", idx_di),
            ("di_spherical", idx_sph),
        ]:
            m = _evaluate_index(idx, queries, targets, n)
            scaling[key].append(m)
            print(
                f"n={n:4d} {key:13s} recall={100*m['recall']:5.1f}%  "
                f"checks={m['mean_checks']:6.1f} ({100*m['frac_scanned']:4.1f}%)  "
                f"space={m['space_expansion']:5.2f}x  "
                f"q={m['query_ms']:5.2f}ms  build={m['build_seconds']:5.2f}s"
            )

    slopes: Dict[str, Dict[str, float]] = {}
    for key, rows in scaling.items():
        slopes[key] = {
            "rho_q_emp": _fit_power_law([r["n"] for r in rows], [r["mean_checks"] for r in rows]),
            "rho_u_emp": _fit_power_law(
                [r["n"] for r in rows], [r["space_expansion"] for r in rows]
            ),
        }
        print(
            f"SLOPE {key:13s}: hat_rho_q={slopes[key]['rho_q_emp']:.3f}, "
            f"hat_rho_u={slopes[key]['rho_u_emp']:.3f}"
        )

    # Prefix-tree Pareto sweep at n = 3200 across t = 1..20 trees.
    print("\n--- Prefix-tree Recall vs. Checks Pareto Sweep (n=3200, T=20) ---")
    n_sweep = 3200
    t_max = 20
    tree_grid = [1, 2, 3, 4, 6, 8, 12, 16, 20]
    ds_sw = make_clustered_binary_dataset(
        n_points=n_sweep,
        d=d,
        n_clusters=4,
        active_frac=0.40,
        p_active=0.25,
        close_flip=0.15,
        n_queries=100,
        seed=999,
    )
    Xs, qs, ts = ds_sw["data"], ds_sw["queries"], ds_sw["targets"]
    w_s = float(ds_sw["w_global"])
    alpha_s = (float(ds_sw["p_close_11"]) - w_s * w_s) / (w_s * (1.0 - w_s))
    opts_sw = PeelingOptions(
        n_trees=t_max,
        leaf_size=16,
        eta_drop=0.06,
        beta_prime=0.08,
        peel_trials=28,
        universal_mode="sanov",
        seed=17,
    )
    sweep_indices = {
        "dd_tuned": KLBallPeelingIndex(
            Xs, 2, 2, local_close_fn=ds_sw["local_close_fn"], options=opts_sw
        ),
        "dd_sanov": KLBallPeelingIndex(Xs, 2, 2, local_close_fn=None, options=opts_sw),
        "di_lsf": DataIndependentLSFIndex(
            Xs,
            [ds_sw["global_close"]],
            [ds_sw["global_far_same"], ds_sw["global_far_ind"]],
            n_trees=t_max,
            leaf_size=16,
            seed=17,
        ),
        "di_spherical": SphericalLSFIndex(
            Xs, close_corr=alpha_s, n_trees=t_max, leaf_size=16, seed=17
        ),
    }

    sweep: Dict[str, List[Dict[str, float]]] = {k: [] for k in sweep_indices}
    for key, idx in sweep_indices.items():
        for t in tree_grid:
            m = _evaluate_index(idx, qs, ts, n_sweep, max_trees=t)
            sweep[key].append(m)
        last = sweep[key][-1]
        print(
            f"SWEEP {key:13s} t=1..{t_max}: "
            f"t=1 ({100*sweep[key][0]['recall']:4.1f}%, {sweep[key][0]['mean_checks']:5.1f} chk) -> "
            f"t={t_max} ({100*last['recall']:5.1f}%, {last['mean_checks']:6.1f} chk, "
            f"space={last['space_expansion']:5.2f}x)"
        )

    return {
        "params": {
            "ns": ns,
            "d": d,
            "n_clusters": 4,
            "active_frac": 0.40,
            "p_active": 0.25,
            "close_flip": 0.15,
            "n_queries_scale": n_queries,
            "n_trees_scale": n_trees_scale,
            "n_sweep": n_sweep,
            "n_queries_sweep": 100,
            "tree_grid": tree_grid,
        },
        "scaling": scaling,
        "slopes": slopes,
        "sweep": sweep,
    }


# ---------------------------------------------------------------------------
# Experiment 2: Beyond Metrics (4 non-metric / heterogeneous scenarios)
# ---------------------------------------------------------------------------


def run_experiment_2() -> Dict[str, object]:
    print("\n=== Experiment 2: Beyond Metrics (n=1600, d=240, 80 queries) ===")
    n_pts = 1600
    d = 240
    n_q = 80
    n_trees = 12
    results: Dict[str, Dict[str, Dict[str, float]]] = {}

    p_opts_sanov = PeelingOptions(
        n_trees=n_trees,
        leaf_size=16,
        eta_drop=0.06,
        beta_prime=0.08,
        peel_trials=28,
        universal_mode="sanov",
        seed=5,
    )
    p_opts_sym = PeelingOptions(
        n_trees=n_trees,
        leaf_size=16,
        eta_drop=0.06,
        beta_prime=0.08,
        peel_trials=28,
        universal_mode="symbol_dict",
        seed=5,
    )

    # (a) Inverted binary channel: Q = 1 - U on active coordinates.
    ds_inv = make_clustered_binary_dataset(
        n_points=n_pts,
        d=d,
        n_clusters=4,
        active_frac=0.40,
        p_active=0.25,
        close_flip=0.15,
        n_queries=n_q,
        seed=11,
        invert_query=True,
    )
    X_i, q_i, t_i = ds_inv["data"], ds_inv["queries"], ds_inv["targets"]
    p_c_inv, p_fs_inv, p_fi_inv = _empirical_global_tables(
        X_i, q_i, t_i, ds_inv["labels"], 2, 2
    )
    inv_res: Dict[str, Dict[str, float]] = {}
    for label, idx in [
        ("dd_sanov", KLBallPeelingIndex(X_i, 2, 2, local_close_fn=None, options=p_opts_sanov)),
        ("dd_symbol_dict", KLBallPeelingIndex(X_i, 2, 2, local_close_fn=None, options=p_opts_sym)),
        (
            "di_lsf",
            DataIndependentLSFIndex(
                X_i, [p_c_inv], [p_fs_inv, p_fi_inv], n_trees=n_trees, leaf_size=16, seed=5
            ),
        ),
        ("di_spherical", SphericalLSFIndex(X_i, close_corr=0.60, n_trees=n_trees, leaf_size=16, seed=5)),
    ]:
        inv_res[label] = _evaluate_index(idx, q_i, t_i, n_pts)
        m = inv_res[label]
        print(
            f"[Inverted 2x2]  {label:15s} recall={100*m['recall']:5.1f}%  "
            f"checks={m['mean_checks']:6.1f} ({100*m['frac_scanned']:4.1f}%)  "
            f"space={m['space_expansion']:5.2f}x"
        )
    results["inverted_binary"] = inv_res

    # (b) Asymmetric alphabets |U| = 4, |Q| = 3 (non-identity surjective channel).
    ds_asym = make_clustered_asymmetric_dataset(
        n_points=n_pts,
        d=d,
        alphabet_u=4,
        alphabet_q=3,
        n_clusters=4,
        active_frac=0.45,
        noise_prob=0.10,
        n_queries=n_q,
        seed=12,
    )
    X_a, q_a, t_a = ds_asym["data"], ds_asym["queries"], ds_asym["targets"]
    p_c_a, p_fs_a, p_fi_a = _empirical_global_tables(X_a, q_a, t_a, ds_asym["labels"], 4, 3)
    asym_res: Dict[str, Dict[str, float]] = {}
    for label, idx in [
        ("dd_sanov", KLBallPeelingIndex(X_a, 4, 3, local_close_fn=None, options=p_opts_sanov)),
        (
            "di_lsf",
            DataIndependentLSFIndex(
                X_a, [p_c_a], [p_fs_a, p_fi_a], n_trees=n_trees, leaf_size=16, seed=5
            ),
        ),
    ]:
        asym_res[label] = _evaluate_index(idx, q_a, t_a, n_pts)
        m = asym_res[label]
        print(
            f"[Asym 4x3]      {label:15s} recall={100*m['recall']:5.1f}%  "
            f"checks={m['mean_checks']:6.1f} ({100*m['frac_scanned']:4.1f}%)  "
            f"space={m['space_expansion']:5.2f}x"
        )
    results["asymmetric_4x3"] = asym_res

    # (c) Asymmetric non-metric discrete KL-divergence cost (|U| = |Q| = 4).
    ds_kl = make_clustered_kl_cost_dataset(
        n_points=n_pts, d=d, n_clusters=4, active_frac=0.45, beta_temp=3.2, n_queries=n_q, seed=13
    )
    X_k, q_k, t_k = ds_kl["data"], ds_kl["queries"], ds_kl["targets"]
    probs_k = np.asarray(ds_kl["probs"], dtype=float)
    p_c_k, p_fs_k, p_fi_k = _empirical_global_tables(X_k, q_k, t_k, ds_kl["labels"], 4, 4)
    # Spherical baseline embeds symbols as their real Bernoulli probabilities p_s.
    X_k_real = probs_k[X_k]
    q_k_real = probs_k[q_k]
    # Estimate empirical centered cosine correlation for Spherical LSF calibration.
    mu_k = X_k_real.mean(axis=0)
    xc_k = X_k_real - mu_k
    xc_k /= np.maximum(np.linalg.norm(xc_k, axis=1, keepdims=True), 1e-12)
    qc_k = q_k_real - mu_k
    qc_k /= np.maximum(np.linalg.norm(qc_k, axis=1, keepdims=True), 1e-12)
    corr_k = float(np.mean(np.sum(xc_k[t_k] * qc_k, axis=1)))

    kl_res: Dict[str, Dict[str, float]] = {}
    for label, idx, q_in in [
        (
            "dd_sanov",
            KLBallPeelingIndex(X_k, 4, 4, local_close_fn=None, options=p_opts_sanov),
            q_k,
        ),
        (
            "di_lsf",
            DataIndependentLSFIndex(
                X_k, [p_c_k], [p_fs_k, p_fi_k], n_trees=n_trees, leaf_size=16, seed=5
            ),
            q_k,
        ),
        (
            "di_spherical",
            SphericalLSFIndex(
                X_k_real, close_corr=corr_k, n_trees=n_trees, leaf_size=16, seed=5
            ),
            q_k_real,
        ),
    ]:
        kl_res[label] = _evaluate_index(idx, q_in, t_k, n_pts)
        m = kl_res[label]
        print(
            f"[KL Cost 4x4]   {label:15s} recall={100*m['recall']:5.1f}%  "
            f"checks={m['mean_checks']:6.1f} ({100*m['frac_scanned']:4.1f}%)  "
            f"space={m['space_expansion']:5.2f}x"
        )
    kl_res["_meta"] = {
        "mean_close_cost": float(ds_kl["mean_close_cost"]),
        "max_close_cost": float(ds_kl["max_close_cost"]),
        "min_far_cost": float(ds_kl["min_far_cost"]),
        "mean_min_far_cost": float(ds_kl["mean_min_far_cost"]),
        "c_0_3": float(ds_kl["cost_matrix"][0, 3]),
        "c_3_0": float(ds_kl["cost_matrix"][3, 0]),
        "c_0_1_plus_1_3": float(ds_kl["cost_matrix"][0, 1] + ds_kl["cost_matrix"][1, 3]),
    }
    results["kl_cost_4x4"] = kl_res

    # (d) Quantization lifting on continuous clustered Gaussians (Lemma lem:quantization-lifting).
    ds_cont = make_clustered_continuous_dataset(
        n_points=n_pts,
        d=d,
        n_clusters=4,
        b_bound=2.5,
        close_rho=0.85,
        cluster_shift=1.2,
        n_queries=n_q,
        seed=14,
    )
    X_c, q_c, t_c = ds_cont["features_u"], ds_cont["queries"], ds_cont["targets"]
    # Query-oblivious B=4 empirical quantile binning fitted strictly on X_c.
    n_bins = 4
    edges = np.quantile(X_c, np.linspace(0.0, 1.0, n_bins + 1)[1:-1], axis=0)  # (B-1, d)
    X_qbin = np.sum(X_c[:, None, :] > edges[None, :, :], axis=1).astype(np.intp)
    q_qbin = np.sum(q_c[:, None, :] > edges[None, :, :], axis=1).astype(np.intp)

    # Empirical close correlation for Spherical LSF in R^d.
    mu_c = X_c.mean(axis=0)
    xc_n = X_c - mu_c
    xc_n /= np.maximum(np.linalg.norm(xc_n, axis=1, keepdims=True), 1e-12)
    qc_n = q_c - mu_c
    qc_n /= np.maximum(np.linalg.norm(qc_n, axis=1, keepdims=True), 1e-12)
    corr_c = float(np.mean(np.sum(xc_n[t_c] * qc_n, axis=1)))

    # Empirical global 4x4 tables on quantized codes for DI-LSF comparison.
    p_c_q, p_fs_q, p_fi_q = _empirical_global_tables(
        X_qbin, q_qbin, t_c, ds_cont["labels"], n_bins, n_bins
    )

    quant_res: Dict[str, Dict[str, float]] = {}
    for label, idx, q_in in [
        (
            "dd_sanov_q4",
            KLBallPeelingIndex(X_qbin, n_bins, n_bins, local_close_fn=None, options=p_opts_sanov),
            q_qbin,
        ),
        (
            "di_lsf_q4",
            DataIndependentLSFIndex(
                X_qbin, [p_c_q], [p_fs_q, p_fi_q], n_trees=n_trees, leaf_size=16, seed=5
            ),
            q_qbin,
        ),
        (
            "di_spherical_cont",
            SphericalLSFIndex(X_c, close_corr=corr_c, n_trees=n_trees, leaf_size=16, seed=5),
            q_c,
        ),
    ]:
        quant_res[label] = _evaluate_index(idx, q_in, t_c, n_pts)
        m = quant_res[label]
        print(
            f"[Quant Gauss 4] {label:17s} recall={100*m['recall']:5.1f}%  "
            f"checks={m['mean_checks']:6.1f} ({100*m['frac_scanned']:4.1f}%)  "
            f"space={m['space_expansion']:5.2f}x"
        )
    results["quantized_gaussian"] = quant_res
    return results


# ---------------------------------------------------------------------------
# Experiment 3: Certified filter design, convexification & GapSS verification
# ---------------------------------------------------------------------------


def _make_binary_gapss(w_q: float, w_u: float, w11: float) -> Array:
    return np.array(
        [[1.0 - w_q - w_u + w11, w_q - w11], [w_u - w11, w11]], dtype=float
    )


def _solve_and_record(
    name: str,
    close: Sequence[Array],
    far: Sequence[Array],
    weight_q: float = 0.5,
    weight_u: float = 0.5,
    max_outer: int = 35,
    restarts: int = 4,
    seed: int = 0,
    true_close: Optional[Sequence[Array]] = None,
    true_far: Optional[Sequence[Array]] = None,
) -> Dict[str, float | str | bool]:
    opts = SolverOptions(
        weight_q=weight_q,
        weight_u=weight_u,
        max_outer=max_outer,
        restarts=restarts,
        rate_maxiter=60,
        min_step=4e-3,
        separation_margin=1e-4,
        seed=seed,
    )
    t0 = time.perf_counter()
    res = PracticalPDPSolver(close, far, opts).solve()
    elapsed = time.perf_counter() - t0
    if true_close is not None and true_far is not None:
        ev = PracticalPDPSolver(
            true_close,
            true_far,
            SolverOptions(weight_q=weight_q, weight_u=weight_u, separation_margin=1e-6, seed=seed),
        ).certify(np.asarray(res["theta"], dtype=float))
        true_obj = float(ev["certified_objective"])
    else:
        true_obj = float(res["certified_objective"])
    rec = {
        "name": name,
        "shape": f"{close[0].shape[0]}x{close[0].shape[1]}",
        "objective": float(res["objective"]),
        "certified_objective": float(res["certified_objective"]),
        "true_objective": true_obj,
        "rho_q": float(res["rho_q"]),
        "rho_u": float(res["rho_u"]),
        "primal_dual_gap": float(res["primal_dual_gap"]),
        "runtime_seconds": float(elapsed),
        "certified": bool(res["certified"]),
    }
    print(
        f"[Solver] {name:24s} ({rec['shape']:>5s})  "
        f"cert_obj={rec['certified_objective']:.4f}  true={rec['true_objective']:.4f}  "
        f"gap={rec['primal_dual_gap']:.1e}  sec={rec['runtime_seconds']:.3f}"
    )
    return rec


def run_experiment_3() -> Dict[str, object]:
    print("\n=== Experiment 3: Certified Filter Design & GapSS Verification ===")
    solver_rows: List[Dict[str, float | str | bool]] = []

    # 1. Binary robust family.
    solver_rows.append(
        _solve_and_record(
            "binary-robust",
            [make_binary_correlation(0.80), make_binary_correlation(0.72)],
            [make_binary_correlation(0.00), make_binary_correlation(0.12)],
            seed=0,
        )
    )

    # 2. Sparse zero-support subset search (exact zero at P_close(0,1)=0).
    solver_rows.append(
        _solve_and_record(
            "subset-zero-support",
            [_make_binary_gapss(0.1, 0.2, 0.1)],
            [_make_binary_gapss(0.1, 0.2, 0.05)],
            seed=0,
        )
    )

    # 3. Generic asymmetric 8x8 non-metric family.
    rng = np.random.default_rng(101)
    pu = rng.dirichlet(np.ones(8))
    pq = rng.dirichlet(np.ones(8))

    def _rc(strength: float) -> Array:
        sc = rng.normal(size=(8, 8))
        return balance_joint(np.outer(pu, pq) * np.exp(strength * sc), pu, pq)

    solver_rows.append(
        _solve_and_record(
            "asymmetric-8x8",
            [_rc(1.4), _rc(1.0)],
            [_rc(0.05), _rc(-0.25)],
            max_outer=25,
            seed=0,
        )
    )

    # 4. Gauss-Legendre Gaussian bin convergence (exact DI limit = 0.247422 at (0.70, 0.20)).
    # Continuous Corollary cor:gaussian-tradeoff at alpha=0.70, beta=0.20:
    a_g, b_g = 0.70, 0.20
    exact_gauss_di = ((1.0 - a_g * a_g) * (1.0 - b_g * b_g)) / (
        (1.0 - a_g * b_g + a_g - b_g) ** 2
    )
    for bins in (5, 10, 16, 24):
        solver_rows.append(
            _solve_and_record(
                f"gaussian-gl-{bins}",
                [gaussian_grid(0.80, bins=bins), gaussian_grid(0.70, bins=bins)],
                [gaussian_grid(0.00, bins=bins), gaussian_grid(0.20, bins=bins)],
                max_outer=25,
                restarts=3,
                seed=3,
            )
        )

    # 5. Empirical-quantile sample oracle (B=8, N=5000, no norm.cdf, out-of-sample certified).
    unif8 = np.ones(8) / 8.0
    true_qc = [gaussian_quantile_grid(c, bins=8) for c in (0.80, 0.70)]
    true_qf = [gaussian_quantile_grid(c, bins=8) for c in (0.00, 0.20)]
    q_rng = np.random.default_rng(7000)

    def _emp_q8(corr: float, n_samp: int) -> Array:
        pts = q_rng.multivariate_normal([0.0, 0.0], [[1.0, corr], [corr, 1.0]], size=n_samp)
        qg = np.linspace(0.0, 1.0, 9)[1:-1]
        eu = np.quantile(pts[:, 0], qg)
        eq = np.quantile(pts[:, 1], qg)
        iu = np.searchsorted(eu, pts[:, 0], side="right")
        iq = np.searchsorted(eq, pts[:, 1], side="right")
        tab = np.zeros((8, 8), dtype=float)
        np.add.at(tab, (iu, iq), 1.0)
        return balance_joint(tab + 0.5, unif8, unif8)

    solver_rows.append(
        _solve_and_record(
            "gaussian-emp-oracle-5k",
            [_emp_q8(0.80, 5000), _emp_q8(0.70, 5000)],
            [_emp_q8(0.00, 5000), _emp_q8(0.20, 5000)],
            max_outer=25,
            restarts=3,
            seed=0,
            true_close=true_qc,
            true_far=true_qf,
        )
    )

    # 6. 2-bucket AND-filter convexification (DataDependentPDPSolver).
    b1 = _make_binary_gapss(0.08, 0.35, 0.075)
    b2 = _make_binary_gapss(0.35, 0.08, 0.075)
    mb_res = DataDependentPDPSolver(
        [b1, b2], [0.5, 0.5], SolverOptions(max_outer=35, restarts=3, seed=1)
    ).solve_two_bucket_balanced()
    print(
        f"[2-bucket conv] single={mb_res['single_bucket_balanced_rho']:.4f} -> "
        f"2-bucket={mb_res['balanced_rho']:.4f} (lambda={mb_res['lambda_block']:.3f}, "
        f"sec={mb_res['runtime_seconds']:.3f})"
    )

    # 7. Independent cross-certification of GapSS tables (tab:gapss-body / tab:gapss-summary).
    gapss_cert = vgt.verify_all()

    return {
        "exact_gauss_di_070_020": float(exact_gauss_di),
        "solver_rows": solver_rows,
        "two_bucket_convexification": {
            "single_bucket_balanced_rho": float(mb_res["single_bucket_balanced_rho"]),
            "two_bucket_balanced_rho": float(mb_res["balanced_rho"]),
            "certified_rho_q": float(mb_res["certified_rho_q"]),
            "certified_rho_u": float(mb_res["certified_rho_u"]),
            "lambda_block": float(mb_res["lambda_block"]),
            "runtime_seconds": float(mb_res["runtime_seconds"]),
        },
        "gapss_certification": gapss_cert,
    }


def main() -> None:
    t_all = time.perf_counter()
    exp1 = run_experiment_1()
    exp2 = run_experiment_2()
    exp3 = run_experiment_3()
    elapsed = time.perf_counter() - t_all

    payload = {
        "total_runtime_seconds": float(elapsed),
        "experiment_1": exp1,
        "experiment_2": exp2,
        "experiment_3": exp3,
    }
    out_dir = SCRIPT_DIR / "data"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir / "dnns_experiments.json"
    with out_path.open("w", encoding="utf-8") as fh:
        json.dump(payload, fh, indent=2)
    print(f"\nSaved complete experiment payload to {out_path} in {elapsed:.1f}s")


if __name__ == "__main__":
    main()
