"""Reproducible empirical evaluation suite for DNNS (Section ``sec:experiments``).

Runs three complementary experiments backing ``newparts/experiments.tex`` and
``figures/pdp/exp_peeling.tex``:

1. **Scaling & trade-off curves on correlated-far clustered data:**
   - **1A (Apples-to-apples spherical geometry, ``n in {400..12800}``):**
     Balanced opposite-sign clusters on ``S^{d-1}`` (zero global mean, strong
     within-cluster correlation ``beta = 0.80``, local residual correlation
     ``kappa = 0.65``, ``alpha = 0.93``).  Compares 1-point ``L2^2``-ball
     peeling (``lem:hilbert-peeling``) + local centered spherical caps against
     data-independent affine-centered Spherical LSF under identical filter
     parameters (``gamma_0 = 0.05``, ``survival_multiplier = 1.0``, zero
     oversized-bucket drops), plus a prefix-tree recall-vs-checks Pareto sweep
     at ``n = 6400``.
   - **1B (Finite-alphabet DNNS, ``n in {400..6400}``):**
     Clustered correlated-far binary datasets comparing 1-point ``L2^2``-ball
     peeling with tuned local tilts, 1-point ``L2^2``-ball peeling with
     zero-knowledge universal ``M``-capped Sanov KL filters
     (Theorem ``thm:kl-peeling``), and calibrated data-independent LSF
     (Theorem ``thm:score-upper``).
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
    find_dense_l2_ball_1d,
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
# Fair Spherical LSF baselines (unpeeled DI vs. 1-point L2^2-peeled DD)
# ---------------------------------------------------------------------------


def _bivariate_tail_prob(rho: float, z_u: float, z_q: float, n_mc: int = 12000) -> float:
    """Deterministic Monte-Carlo estimate of Pr[X >= z_u, Y >= z_q] for Corr(X,Y)=rho."""
    rng = np.random.default_rng(2026)
    rho_c = float(np.clip(rho, -0.9999, 0.9999))
    x = rng.standard_normal(n_mc)
    y = rho_c * x + math.sqrt(max(0.0, 1.0 - rho_c * rho_c)) * rng.standard_normal(n_mc)
    return float(np.mean((x >= z_u) & (y >= z_q)))


class SphericalLSFIndex:
    """Data-independent branching-tree Spherical LSF on affine-centered vectors.

    Centers database points by their global empirical mean, projects onto
    ``S^{d-1}``, and builds ``n_trees`` random Gaussian spherical-cap trees.
    Oversized filters (``cnt > 0.85 * n_cur``) are preserved as leaf children
    (never silently dropped), faithfully reflecting correlated-cluster stalling.
    """

    def __init__(
        self,
        data: Array,
        close_corr: float,
        n_trees: int = 6,
        leaf_size: int = 16,
        gamma_0: float = 0.05,
        survival_multiplier: float = 1.0,
        max_filters_per_node: int = 40,
        max_depth: int = 12,
        seed: int = 0,
    ) -> None:
        raw = np.asarray(data, dtype=float)
        self.n, self.d = raw.shape
        self.leaf_size = leaf_size
        self.gamma_0 = gamma_0
        self.max_depth = max_depth
        self.rng = np.random.default_rng(seed)

        # Query-oblivious global affine centering onto S^{d-1}.
        self.center = raw.mean(axis=0)
        centered = raw - self.center[None, :]
        norms = np.linalg.norm(centered, axis=1, keepdims=True)
        self.unit_data = centered / np.where(norms > 1e-12, norms, 1.0)

        self.z_thr = float(norm.isf(gamma_0))
        self.tau = self.z_thr / math.sqrt(self.d)
        p1 = max(0.01, _bivariate_tail_prob(close_corr, self.z_thr, self.z_thr))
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
        proj = sub @ g.T
        cap = int(0.85 * indices.size)
        vecs = []
        children = []
        nonempty = 0
        oversized = 0
        for r in range(self.n_filt):
            ok = proj[:, r] >= self.tau
            cnt = int(ok.sum())
            if cnt == 0:
                continue
            nonempty += 1
            vecs.append(g[r])
            if cnt > cap:
                oversized += 1
                children.append({"leaf": True, "indices": indices[ok]})
            else:
                children.append(self._build(indices[ok], depth + 1))
        if not children or (nonempty > 0 and oversized * 2 >= nonempty):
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
    ) -> Tuple[Optional[int], Dict[str, int]]:
        q_u = self._normalize_query(q)
        checked: set[int] = set()
        stats = {"candidate_checks": 0, "filter_evals": 0}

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
            scores = node["vecs"] @ q_u
            stats["filter_evals"] += int(scores.size)
            for s_val, child in zip(scores, node["children"]):
                if float(s_val) >= self.tau:
                    hit = _visit(child)
                    if hit is not None:
                        return hit
            return None

        for t in self.trees:
            hit = _visit(t)
            if hit is not None:
                return hit, stats
        return None, stats

    def tree_stats(self) -> Dict[str, float]:
        leaves = refs = 0

        def _walk(node: Dict[str, object]) -> None:
            nonlocal leaves, refs
            if bool(node["leaf"]):
                leaves += 1
                refs += int(node["indices"].size)
            else:
                for ch in node["children"]:
                    _walk(ch)

        for t in self.trees:
            _walk(t)
        return {
            "n_trees": float(len(self.trees)),
            "leaf_nodes": float(leaves),
            "space_refs": float(refs),
            "space_expansion": float(refs) / max(1, self.n),
            "build_seconds": float(self.build_seconds),
        }


class PeeledSphericalLSFIndex:
    """Data-dependent 1-point ``L2^2``-ball peeling + local centered Spherical LSF.

    Uses the exact same Case-1 1-point Hilbert peeling primitive
    (``find_dense_l2_ball_1d``, Lemma ``lem:hilbert-peeling``) as
    ``KLBallPeelingIndex``, paired with the exact same spherical-cap filter
    primitive as ``SphericalLSFIndex`` centered at the peeled local centroid
    ``w`` (so the comparison isolates the pure algorithmic gain of data-dependent
    peeling).
    """

    def __init__(
        self,
        data: Array,
        local_corr: float,
        n_trees: int = 6,
        leaf_size: int = 16,
        gamma_0: float = 0.05,
        survival_multiplier: float = 1.0,
        max_filters_per_node: int = 40,
        max_depth: int = 12,
        eta_drop: float = 0.10,
        beta_prime: float = 0.10,
        peel_trials: int = 32,
        seed: int = 0,
    ) -> None:
        self.raw = np.asarray(data, dtype=float)
        self.n, self.d = self.raw.shape
        self.leaf_size = leaf_size
        self.max_depth = max_depth
        self.eta_drop = eta_drop
        self.beta_prime = beta_prime
        self.peel_trials = peel_trials
        self.rng = np.random.default_rng(seed)

        # Normalize rows onto S^{d-1} scaled by sqrt(d) so average squared norm is 1.
        row_nrm = np.linalg.norm(self.raw, axis=1, keepdims=True)
        self.unit_raw = self.raw / np.where(row_nrm > 1e-12, row_nrm, 1.0)
        self.scaled = self.unit_raw * math.sqrt(self.d)

        self.z_thr = float(norm.isf(gamma_0))
        self.tau = self.z_thr / math.sqrt(self.d)
        p1 = max(0.01, _bivariate_tail_prob(local_corr, self.z_thr, self.z_thr))
        self.n_filt = max(
            2, min(max_filters_per_node, int(math.ceil(survival_multiplier / p1)))
        )

        start = time.perf_counter()
        all_idx = np.arange(self.n, dtype=np.intp)
        w0 = np.zeros(self.d, dtype=float)
        self.trees = [self._build(all_idx, w0, 1.0, 0, False) for _ in range(n_trees)]
        self.build_seconds = time.perf_counter() - start

    def _build(
        self, indices: Array, w: Array, radius: float, depth: int, in_lsf: bool
    ) -> Dict[str, object]:
        if indices.size <= self.leaf_size or depth >= self.max_depth:
            return {"kind": "leaf", "indices": indices}
        sub = self.scaled[indices]
        if not in_lsf and radius > self.eta_drop + 1e-6:
            peeled = find_dense_l2_ball_1d(
                sub, w, radius, self.eta_drop, self.beta_prime, self.peel_trials, self.rng
            )
            if peeled is not None:
                mask, new_w, new_r = peeled
                rem = indices[~mask]
                return {
                    "kind": "peel",
                    "left": self._build(indices[mask], new_w, new_r, depth + 1, False),
                    "right": (
                        self._build(rem, w, radius, depth + 1, False) if rem.size > 0 else None
                    ),
                }

        # Case 2: local spherical caps centered around the peeled centroid w.
        c_sub = sub - w[None, :]
        nrms = np.linalg.norm(c_sub, axis=1, keepdims=True)
        u_sub = c_sub / np.where(nrms > 1e-12, nrms, 1.0)
        g = self.rng.standard_normal((self.n_filt, self.d))
        g /= np.maximum(np.linalg.norm(g, axis=1, keepdims=True), 1e-12)
        proj = u_sub @ g.T
        cap = int(0.85 * indices.size)
        vecs = []
        children = []
        nonempty = 0
        oversized = 0
        for r in range(self.n_filt):
            ok = proj[:, r] >= self.tau
            cnt = int(ok.sum())
            if cnt == 0:
                continue
            nonempty += 1
            vecs.append(g[r])
            if cnt > cap:
                oversized += 1
                children.append({"kind": "leaf", "indices": indices[ok]})
            else:
                children.append(self._build(indices[ok], w, radius, depth + 1, True))
        if not children or (nonempty > 0 and oversized * 2 >= nonempty):
            return {"kind": "leaf", "indices": indices}
        return {
            "kind": "lsf",
            "center": w,
            "vecs": np.asarray(vecs, dtype=float),
            "children": children,
        }

    def query(
        self,
        q: Array,
        is_close_fn: Callable[[int, Array], bool],
    ) -> Tuple[Optional[int], Dict[str, int]]:
        q_arr = np.asarray(q, dtype=float)
        qn = float(np.linalg.norm(q_arr))
        q_s = (q_arr / qn if qn > 1e-12 else np.zeros(self.d)) * math.sqrt(self.d)
        checked: set[int] = set()
        stats = {"candidate_checks": 0, "filter_evals": 0}

        def _visit(node: Optional[Dict[str, object]]) -> Optional[int]:
            if node is None:
                return None
            kind = node["kind"]
            if kind == "leaf":
                for idx in node["indices"]:
                    idx_int = int(idx)
                    if idx_int in checked:
                        continue
                    checked.add(idx_int)
                    stats["candidate_checks"] += 1
                    if is_close_fn(idx_int, self.raw[idx_int]):
                        return idx_int
                return None
            if kind == "peel":
                hit = _visit(node["left"])
                return hit if hit is not None else _visit(node["right"])
            qc = q_s - node["center"]
            nrm = float(np.linalg.norm(qc))
            qu = qc / nrm if nrm > 1e-12 else np.zeros(self.d, dtype=float)
            scores = node["vecs"] @ qu
            stats["filter_evals"] += int(scores.size)
            for s_val, child in zip(scores, node["children"]):
                if float(s_val) >= self.tau:
                    hit = _visit(child)
                    if hit is not None:
                        return hit
            return None

        for t in self.trees:
            hit = _visit(t)
            if hit is not None:
                return hit, stats
        return None, stats

    def tree_stats(self) -> Dict[str, float]:
        peel = lsf = leaves = refs = 0

        def _walk(node: Optional[Dict[str, object]]) -> None:
            nonlocal peel, lsf, leaves, refs
            if node is None:
                return
            kind = node["kind"]
            if kind == "leaf":
                leaves += 1
                refs += int(node["indices"].size)
            elif kind == "peel":
                peel += 1
                _walk(node["left"])
                _walk(node["right"])
            else:
                lsf += 1
                for ch in node["children"]:
                    _walk(ch)

        for t in self.trees:
            _walk(t)
        return {
            "n_trees": float(len(self.trees)),
            "peel_nodes": float(peel),
            "lsf_nodes": float(lsf),
            "leaf_nodes": float(leaves),
            "space_refs": float(refs),
            "space_expansion": float(refs) / max(1, self.n),
            "build_seconds": float(self.build_seconds),
        }


# ---------------------------------------------------------------------------
# Generic helpers for evaluation, power-law fits, and dataset generators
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


def make_clustered_sphere_dataset(
    n_points: int = 3200,
    d: int = 240,
    beta_core: float = 0.80,
    kappa_local: float = 0.65,
    n_queries: int = 100,
    seed: int = 0,
) -> Dict[str, object]:
    """Generate 4 balanced opposite-sign clusters on ``S^{d-1}`` with zero global mean.

    Cluster centers are ``(+/- e_1, +/- e_2)`` in orthogonal halves of ``R^d``,
    so global centering removes zero correlation while points within a cluster
    have pairwise correlation ``beta_core`` and planted pairs have total
    correlation ``alpha = beta_core + (1 - beta_core) * kappa_local``.
    """
    rng = np.random.default_rng(seed)
    n_clusters = 4
    labels = np.repeat(np.arange(n_clusters), (n_points + n_clusters - 1) // n_clusters)[:n_points]
    rng.shuffle(labels)

    centers = np.zeros((n_clusters, d), dtype=float)
    half = d // 2
    centers[0, :half] = 1.0
    centers[1, :half] = -1.0
    centers[2, half:] = 1.0
    centers[3, half:] = -1.0
    centers /= np.linalg.norm(centers, axis=1, keepdims=True)

    raw = rng.standard_normal((n_points, d))
    data = np.empty((n_points, d), dtype=float)
    for c in range(n_clusters):
        idx = np.nonzero(labels == c)[0]
        noise = raw[idx] - (raw[idx] @ centers[c])[:, None] * centers[c][None, :]
        noise /= np.maximum(np.linalg.norm(noise, axis=1, keepdims=True), 1e-12)
        data[idx] = math.sqrt(beta_core) * centers[c][None, :] + math.sqrt(1.0 - beta_core) * noise

    targets = rng.choice(n_points, size=n_queries, replace=False)
    queries = np.empty((n_queries, d), dtype=float)
    for qi, tgt in enumerate(targets):
        c = int(labels[tgt])
        u = data[tgt]
        u_perp = (u - math.sqrt(beta_core) * centers[c]) / math.sqrt(1.0 - beta_core)
        z = rng.standard_normal(d)
        z -= float(z @ centers[c]) * centers[c]
        z -= float(z @ u_perp) * u_perp
        z /= max(1e-12, float(np.linalg.norm(z)))
        q_perp = kappa_local * u_perp + math.sqrt(1.0 - kappa_local * kappa_local) * z
        queries[qi] = math.sqrt(beta_core) * centers[c] + math.sqrt(1.0 - beta_core) * q_perp

    alpha = beta_core + (1.0 - beta_core) * kappa_local
    rho_dd_theory = (1.0 - kappa_local) / (1.0 + kappa_local)
    rho_di_theory = ((1.0 - alpha * alpha) * (1.0 - beta_core * beta_core)) / (
        (1.0 - alpha * beta_core + alpha - beta_core) ** 2
    )
    return {
        "data": data,
        "labels": labels,
        "queries": queries,
        "targets": targets,
        "alpha": float(alpha),
        "beta_core": float(beta_core),
        "kappa_local": float(kappa_local),
        "rho_dd_theory": float(rho_dd_theory),
        "rho_di_theory": float(rho_di_theory),
    }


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
# Experiment 1: Apples-to-apples Spherical Peeling + Finite-Alphabet DNNS
# ---------------------------------------------------------------------------


def run_experiment_1() -> Dict[str, object]:
    print("\n=== Experiment 1A: Apples-to-Apples Spherical Peeling vs. DI Spherical LSF ===")
    ns_sph = [400, 800, 1600, 3200, 6400, 12800]
    d = 240
    n_queries_sph = 100
    t_cap_sph = 8
    target_recall = 0.90
    gamma_0_sph = 0.15
    leaf_size_sph = 8

    sph_scaling: Dict[str, List[Dict[str, float]]] = {
        "dd_peel_sph": [],
        "di_spherical": [],
    }
    meta_sph: Dict[str, float] = {}
    for n in ns_sph:
        ds = make_clustered_sphere_dataset(
            n_points=n,
            d=d,
            beta_core=0.80,
            kappa_local=0.65,
            n_queries=n_queries_sph,
            seed=100 + n,
        )
        meta_sph = {
            "alpha": float(ds["alpha"]),
            "beta_core": float(ds["beta_core"]),
            "kappa_local": float(ds["kappa_local"]),
            "rho_dd_theory": float(ds["rho_dd_theory"]),
            "rho_di_theory": float(ds["rho_di_theory"]),
            "gamma_0": float(gamma_0_sph),
            "leaf_size": int(leaf_size_sph),
            "target_recall": float(target_recall),
        }
        idx_dd = PeeledSphericalLSFIndex(
            ds["data"],
            local_corr=float(ds["kappa_local"]),
            n_trees=t_cap_sph,
            leaf_size=leaf_size_sph,
            gamma_0=gamma_0_sph,
            survival_multiplier=1.0,
            seed=7,
        )
        idx_di = SphericalLSFIndex(
            ds["data"],
            close_corr=float(ds["alpha"]),
            n_trees=t_cap_sph,
            leaf_size=leaf_size_sph,
            gamma_0=gamma_0_sph,
            survival_multiplier=1.0,
            seed=7,
        )
        for key, idx in [("dd_peel_sph", idx_dd), ("di_spherical", idx_di)]:
            chosen: Optional[Dict[str, float]] = None
            for t_use in range(1, t_cap_sph + 1):
                cand = _evaluate_index(idx, ds["queries"], ds["targets"], n, max_trees=t_use)
                chosen = cand
                if cand["recall"] >= target_recall:
                    break
            assert chosen is not None
            sph_scaling[key].append(chosen)
            print(
                f"[Sph] n={n:5d} {key:13s} T={chosen['n_trees']:2d} recall={100*chosen['recall']:5.1f}%  "
                f"checks={chosen['mean_checks']:6.1f} ({100*chosen['frac_scanned']:4.1f}%)  "
                f"space={chosen['space_expansion']:5.1f}x"
            )

    sph_slopes: Dict[str, Dict[str, float]] = {}
    for key, rows in sph_scaling.items():
        sph_slopes[key] = {
            "rho_q_emp": _fit_power_law([r["n"] for r in rows], [r["mean_checks"] for r in rows]),
            "rho_u_emp": _fit_power_law(
                [r["n"] for r in rows], [r["space_expansion"] for r in rows]
            ),
        }
        print(
            f"[Sph SLOPE] {key:13s}: hat_rho_q={sph_slopes[key]['rho_q_emp']:.3f}, "
            f"hat_rho_u={sph_slopes[key]['rho_u_emp']:.3f}"
        )

    # Prefix-tree Recall-vs-Checks Pareto sweep at n = 6400 across t = 1..8 trees.
    print("\n--- Spherical Prefix-Tree Pareto Sweep (n=6400, T=8) ---")
    n_sweep = 6400
    t_max = 8
    tree_grid = [1, 2, 3, 4, 5, 6, 8]
    ds_sw = make_clustered_sphere_dataset(
        n_points=n_sweep,
        d=d,
        beta_core=0.80,
        kappa_local=0.65,
        n_queries=120,
        seed=999,
    )
    sw_indices = {
        "dd_peel_sph": PeeledSphericalLSFIndex(
            ds_sw["data"],
            local_corr=float(ds_sw["kappa_local"]),
            n_trees=t_max,
            leaf_size=leaf_size_sph,
            gamma_0=gamma_0_sph,
            survival_multiplier=1.0,
            seed=17,
        ),
        "di_spherical": SphericalLSFIndex(
            ds_sw["data"],
            close_corr=float(ds_sw["alpha"]),
            n_trees=t_max,
            leaf_size=leaf_size_sph,
            gamma_0=gamma_0_sph,
            survival_multiplier=1.0,
            seed=17,
        ),
    }
    sph_sweep: Dict[str, List[Dict[str, float]]] = {k: [] for k in sw_indices}
    for key, idx in sw_indices.items():
        for t in tree_grid:
            m = _evaluate_index(idx, ds_sw["queries"], ds_sw["targets"], n_sweep, max_trees=t)
            sph_sweep[key].append(m)
        first, last = sph_sweep[key][0], sph_sweep[key][-1]
        print(
            f"[Sph SWEEP] {key:13s}: t=1 ({100*first['recall']:4.1f}%, {first['mean_checks']:5.1f} chk) "
            f"-> t={t_max} ({100*last['recall']:5.1f}%, {last['mean_checks']:6.1f} chk, "
            f"space={last['space_expansion']:5.1f}x)"
        )

    # Experiment 1B: Finite-Alphabet DNNS Scaling (clustered binary, n = 400..6400).
    print("\n=== Experiment 1B: Finite-Alphabet DNNS Scaling (Clustered Binary) ===")
    ns_bin = [400, 800, 1600, 3200, 6400]
    n_queries_bin = 80
    n_trees_bin = 12
    bin_scaling: Dict[str, List[Dict[str, float]]] = {
        "dd_tuned": [],
        "dd_sanov": [],
        "di_lsf": [],
    }
    for n in ns_bin:
        ds_b = make_clustered_binary_dataset(
            n_points=n,
            d=d,
            n_clusters=4,
            active_frac=0.40,
            p_active=0.25,
            close_flip=0.15,
            n_queries=n_queries_bin,
            seed=200 + n,
        )
        Xb, qb, tb = ds_b["data"], ds_b["queries"], ds_b["targets"]
        p_opts = PeelingOptions(
            n_trees=n_trees_bin,
            leaf_size=16,
            eta_drop=0.06,
            beta_prime=0.08,
            peel_trials=28,
            survival_multiplier=1.35,
            universal_mode="sanov",
            seed=7,
        )
        idx_tuned = KLBallPeelingIndex(
            Xb, 2, 2, local_close_fn=ds_b["local_close_fn"], options=p_opts
        )
        idx_sanov = KLBallPeelingIndex(Xb, 2, 2, local_close_fn=None, options=p_opts)
        idx_di = DataIndependentLSFIndex(
            Xb,
            [ds_b["global_close"]],
            [ds_b["global_far_same"], ds_b["global_far_ind"]],
            n_trees=n_trees_bin,
            leaf_size=16,
            seed=7,
        )
        for key, idx in [
            ("dd_tuned", idx_tuned),
            ("dd_sanov", idx_sanov),
            ("di_lsf", idx_di),
        ]:
            m = _evaluate_index(idx, qb, tb, n)
            bin_scaling[key].append(m)
            print(
                f"[Bin] n={n:5d} {key:10s} recall={100*m['recall']:5.1f}%  "
                f"checks={m['mean_checks']:6.1f} ({100*m['frac_scanned']:4.1f}%)  "
                f"space={m['space_expansion']:6.1f}x  b={m['build_seconds']:4.2f}s"
            )

    bin_slopes: Dict[str, Dict[str, float]] = {}
    for key, rows in bin_scaling.items():
        bin_slopes[key] = {
            "rho_q_emp": _fit_power_law([r["n"] for r in rows], [r["mean_checks"] for r in rows]),
            "rho_u_emp": _fit_power_law(
                [r["n"] for r in rows], [r["space_expansion"] for r in rows]
            ),
        }
        print(
            f"[Bin SLOPE] {key:10s}: hat_rho_q={bin_slopes[key]['rho_q_emp']:.3f}, "
            f"hat_rho_u={bin_slopes[key]['rho_u_emp']:.3f}"
        )

    return {
        "sphere": {
            "params": {
                "ns": ns_sph,
                "d": d,
                "n_queries_scale": n_queries_sph,
                "t_cap_scale": t_cap_sph,
                "n_sweep": n_sweep,
                "tree_grid": tree_grid,
                **meta_sph,
            },
            "scaling": sph_scaling,
            "slopes": sph_slopes,
            "sweep": sph_sweep,
        },
        "binary": {
            "params": {
                "ns": ns_bin,
                "d": d,
                "n_clusters": 4,
                "active_frac": 0.40,
                "p_active": 0.25,
                "close_flip": 0.15,
                "n_queries_scale": n_queries_bin,
                "n_trees_scale": n_trees_bin,
            },
            "scaling": bin_scaling,
            "slopes": bin_slopes,
        },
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
                X_i,
                [p_c_inv],
                [p_fs_inv, p_fi_inv],
                n_trees=n_trees,
                leaf_size=16,
                max_filters_per_node=8,
                max_depth=6,
                seed=5,
            ),
        ),
        (
            "di_spherical",
            SphericalLSFIndex(
                X_i, close_corr=0.60, n_trees=n_trees, leaf_size=16, gamma_0=0.20, seed=5
            ),
        ),
    ]:
        inv_res[label] = _evaluate_index(idx, q_i, t_i, n_pts)
        m = inv_res[label]
        print(
            f"[Inverted 2x2]  {label:15s} recall={100*m['recall']:5.1f}%  "
            f"checks={m['mean_checks']:6.1f} ({100*m['frac_scanned']:4.1f}%)  "
            f"space={m['space_expansion']:6.1f}x"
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
                X_a,
                [p_c_a],
                [p_fs_a, p_fi_a],
                n_trees=n_trees,
                leaf_size=16,
                max_filters_per_node=8,
                max_depth=6,
                seed=5,
            ),
        ),
    ]:
        asym_res[label] = _evaluate_index(idx, q_a, t_a, n_pts)
        m = asym_res[label]
        print(
            f"[Asym 4x3]      {label:15s} recall={100*m['recall']:5.1f}%  "
            f"checks={m['mean_checks']:6.1f} ({100*m['frac_scanned']:4.1f}%)  "
            f"space={m['space_expansion']:6.1f}x"
        )
    results["asymmetric_4x3"] = asym_res

    # (c) Asymmetric non-metric discrete KL-divergence cost (|U| = |Q| = 4).
    ds_kl = make_clustered_kl_cost_dataset(
        n_points=n_pts, d=d, n_clusters=4, active_frac=0.45, beta_temp=3.2, n_queries=n_q, seed=13
    )
    X_k, q_k, t_k = ds_kl["data"], ds_kl["queries"], ds_kl["targets"]
    probs_k = np.asarray(ds_kl["probs"], dtype=float)
    p_c_k, p_fs_k, p_fi_k = _empirical_global_tables(X_k, q_k, t_k, ds_kl["labels"], 4, 4)
    X_k_real = probs_k[X_k]
    q_k_real = probs_k[q_k]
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
                X_k,
                [p_c_k],
                [p_fs_k, p_fi_k],
                n_trees=n_trees,
                leaf_size=16,
                max_filters_per_node=8,
                max_depth=6,
                seed=5,
            ),
            q_k,
        ),
        (
            "di_spherical",
            SphericalLSFIndex(
                X_k_real, close_corr=corr_k, n_trees=n_trees, leaf_size=16, gamma_0=0.20, seed=5
            ),
            q_k_real,
        ),
    ]:
        kl_res[label] = _evaluate_index(idx, q_in, t_k, n_pts)
        m = kl_res[label]
        print(
            f"[KL Cost 4x4]   {label:15s} recall={100*m['recall']:5.1f}%  "
            f"checks={m['mean_checks']:6.1f} ({100*m['frac_scanned']:4.1f}%)  "
            f"space={m['space_expansion']:6.1f}x"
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
    n_bins = 4
    edges = np.quantile(X_c, np.linspace(0.0, 1.0, n_bins + 1)[1:-1], axis=0)
    X_qbin = np.sum(X_c[:, None, :] > edges[None, :, :], axis=1).astype(np.intp)
    q_qbin = np.sum(q_c[:, None, :] > edges[None, :, :], axis=1).astype(np.intp)

    mu_c = X_c.mean(axis=0)
    xc_n = X_c - mu_c
    xc_n /= np.maximum(np.linalg.norm(xc_n, axis=1, keepdims=True), 1e-12)
    qc_n = q_c - mu_c
    qc_n /= np.maximum(np.linalg.norm(qc_n, axis=1, keepdims=True), 1e-12)
    corr_c = float(np.mean(np.sum(xc_n[t_c] * qc_n, axis=1)))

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
                X_qbin,
                [p_c_q],
                [p_fs_q, p_fi_q],
                n_trees=n_trees,
                leaf_size=16,
                max_filters_per_node=8,
                max_depth=6,
                seed=5,
            ),
            q_qbin,
        ),
        (
            "di_spherical_cont",
            SphericalLSFIndex(
                X_c, close_corr=corr_c, n_trees=n_trees, leaf_size=16, gamma_0=0.20, seed=5
            ),
            q_c,
        ),
    ]:
        quant_res[label] = _evaluate_index(idx, q_in, t_c, n_pts)
        m = quant_res[label]
        print(
            f"[Quant Gauss 4] {label:17s} recall={100*m['recall']:5.1f}%  "
            f"checks={m['mean_checks']:6.1f} ({100*m['frac_scanned']:4.1f}%)  "
            f"space={m['space_expansion']:6.1f}x"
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

    solver_rows.append(
        _solve_and_record(
            "binary-robust",
            [make_binary_correlation(0.80), make_binary_correlation(0.72)],
            [make_binary_correlation(0.00), make_binary_correlation(0.12)],
            seed=0,
        )
    )
    solver_rows.append(
        _solve_and_record(
            "subset-zero-support",
            [_make_binary_gapss(0.1, 0.2, 0.1)],
            [_make_binary_gapss(0.1, 0.2, 0.05)],
            seed=0,
        )
    )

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
