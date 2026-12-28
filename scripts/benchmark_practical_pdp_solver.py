"""Reproducible stress tests for practical PDP filter design and KL-ball peeling.

Covers both the data-independent single-filter solver (``PracticalPDPSolver``)
and the data-dependent KL-ball peeling pipeline (``DataDependentPDPSolver`` and
``KLBallPeelingIndex``):

1. Structured finite-alphabet instances (binary, Gauss-Legendre Gaussian
   grids, asymmetric 8x8 couplings, sparse zero-support subset search, and
   near-linear-space / constant-query endpoints).
2. Sampling-noise and empirical-quantile oracle robustness — evaluating every
   learned filter **out of sample** on the clean ground-truth laws, using only
   empirical sample quantiles (never ground-truth ``norm.cdf``).
3. Data-dependent multi-bucket filter design (2-bucket AND-filter convexification
   and GapSS zero-core / one-core improvements over data-independent PDP).
4. End-to-end ``KLBallPeelingIndex`` vs. ``DataIndependentLSFIndex`` on a
   clustered correlated-far binary dataset.

Results are written to ``scripts/data/practical_pdp_benchmark.csv``.
"""

from __future__ import annotations

import csv
import os
import time
from typing import Dict, List, Sequence

import numpy as np

from kl_ball_peeling import (
    DataIndependentLSFIndex,
    FeaturePeelingOptions,
    FeatureSpacePeelingIndex,
    KLBallPeelingIndex,
    PeelingOptions,
    make_clustered_asymmetric_dataset,
    make_clustered_binary_dataset,
    make_clustered_continuous_dataset,
)
from practical_pdp_solver import (
    Array,
    DataDependentPDPSolver,
    PracticalPDPSolver,
    SolverOptions,
    balance_joint,
    gaussian_grid,
    gaussian_quantile_grid,
    make_binary_correlation,
)


def _run_di(
    name: str,
    close: Sequence[Array],
    far: Sequence[Array],
    seed: int,
    max_outer: int = 35,
    restarts: int = 4,
    separation_margin: float = 1e-4,
    weight_q: float = 0.5,
    weight_u: float = 0.5,
    true_close: Sequence[Array] | None = None,
    true_far: Sequence[Array] | None = None,
) -> Dict[str, float | str | int]:
    options = SolverOptions(
        weight_q=weight_q,
        weight_u=weight_u,
        max_outer=max_outer,
        restarts=restarts,
        rate_maxiter=60,
        min_step=4e-3,
        separation_margin=separation_margin,
        seed=seed,
    )
    start = time.perf_counter()
    result = PracticalPDPSolver(close, far, options).solve()
    elapsed = time.perf_counter() - start

    # Out-of-sample evaluation on clean ground-truth laws when provided.
    if true_close is not None and true_far is not None:
        eval_opts = SolverOptions(
            weight_q=weight_q,
            weight_u=weight_u,
            separation_margin=1e-6,
            seed=seed,
        )
        true_solver = PracticalPDPSolver(true_close, true_far, eval_opts)
        true_eval = true_solver.certify(np.asarray(result["theta"], dtype=float))
        true_obj = float(true_eval["certified_objective"])
    else:
        true_obj = float(result["certified_objective"])

    return {
        "case": name,
        "seed": seed,
        "dimension": close[0].shape[0],
        "objective": float(result["objective"]),
        "certified_objective": float(result["certified_objective"]),
        "true_objective": true_obj,
        "rho_q": float(result["rho_q"]),
        "rho_u": float(result["rho_u"]),
        "J_close": float(result["J_close"]),
        "J_far": float(result["J_far"]),
        "delta": float(result["delta"]),
        "separation": float(result["separation"]),
        "primal_dual_gap": float(result["primal_dual_gap"]),
        "runtime_seconds": elapsed,
        "feasible": int(bool(result["feasible"])),
        "certified": int(bool(result["certified"])),
    }


def _random_coupling(
    rng: np.random.Generator,
    p_u: Array,
    p_q: Array,
    strength: float,
) -> Array:
    score = rng.normal(size=(p_u.size, p_q.size))
    raw = np.outer(p_u, p_q) * np.exp(strength * score)
    return balance_joint(raw, p_u, p_q)


def _sample_and_balance(
    p: Array,
    samples: int,
    rng: np.random.Generator,
    p_u: Array,
    p_q: Array,
) -> Array:
    counts = rng.multinomial(samples, p.ravel()).reshape(p.shape)
    noisy = counts.astype(float) + 0.5
    return balance_joint(noisy, p_u, p_q)


def _sample_gaussian_empirical_quantiles(
    correlation: float,
    samples: int,
    bins: int,
    rng: np.random.Generator,
) -> Array:
    """Bin a bivariate Gaussian using ONLY empirical sample quantiles (no norm.cdf)."""
    points = rng.multivariate_normal(
        [0.0, 0.0], [[1.0, correlation], [correlation, 1.0]], size=samples
    )
    q_grid = np.linspace(0.0, 1.0, bins + 1)[1:-1]
    edges_u = np.quantile(points[:, 0], q_grid)
    edges_q = np.quantile(points[:, 1], q_grid)
    index_u = np.searchsorted(edges_u, points[:, 0], side="right")
    index_q = np.searchsorted(edges_q, points[:, 1], side="right")
    table = np.zeros((bins, bins), dtype=float)
    np.add.at(table, (index_u, index_q), 1.0)
    return table + 0.5


def _make_binary_gapss(w_q: float, w_u: float, w11: float) -> Array:
    return np.array([
        [1.0 - w_q - w_u + w11, w_q - w11],
        [w_u - w11, w11],
    ], dtype=float)


def _summarize(rows: Sequence[Dict[str, float | str | int]]) -> None:
    by_case: Dict[str, List[Dict[str, float | str | int]]] = {}
    for row in rows:
        by_case.setdefault(str(row["case"]), []).append(row)
    print(
        "case                          runs  obj(mean±sd)     true_obj   rho_q   rho_u   pd_gap    sec"
    )
    for case, group in by_case.items():
        objectives = np.array([float(x["objective"]) for x in group])
        true_objs = np.array([float(x["true_objective"]) for x in group])
        rho_q = np.array([float(x["rho_q"]) for x in group])
        rho_u = np.array([float(x["rho_u"]) for x in group])
        pd_gap = np.array([float(x["primal_dual_gap"]) for x in group])
        seconds = np.array([float(x["runtime_seconds"]) for x in group])
        print(
            f"{case:28s} {len(group):4d}  "
            f"{objectives.mean():.4f}±{objectives.std():.4f}    "
            f"{true_objs.mean():.4f}    "
            f"{rho_q.mean():.4f}  {rho_u.mean():.4f}  "
            f"{pd_gap.max():.1e}  {seconds.mean():.3f}"
        )


def _run_dd_peeling_summary() -> None:
    print("\n--- Data-dependent KL-ball peeling benchmarks ---")

    # 1. GapSS Panel (b) from Section 10: w_q=0.1, w_u=0.2, w_1=0.1, w_2=0.05
    # Compare convexified balanced data-independent frontier vs. data-dependent zero-core bucket.
    di_close = [_make_binary_gapss(0.1, 0.2, 0.1)]
    di_far = [_make_binary_gapss(0.1, 0.2, 0.05)]
    di_pts = [
        (float(r["rho_q"]), float(r["rho_u"]))
        for wq in (0.1, 0.3, 0.5, 0.6, 0.7, 0.85, 0.95)
        for r in [PracticalPDPSolver(di_close, di_far, SolverOptions(weight_q=wq, weight_u=1.0 - wq, max_theta=8.0, max_outer=40, restarts=3, seed=0)).solve()]
        if bool(r["feasible"])
    ]
    di_bal = min(max(rq, ru) for rq, ru in di_pts)
    for i in range(len(di_pts)):
        rq1, ru1 = di_pts[i]
        for j in range(i + 1, len(di_pts)):
            rq2, ru2 = di_pts[j]
            if (rq1 - ru1) * (rq2 - ru2) < 0.0:
                a = -(rq2 - ru2) / ((rq1 - ru1) - (rq2 - ru2))
                di_bal = min(di_bal, a * rq1 + (1.0 - a) * rq2)

    # Zero-core active sub-universe decomposition: pi_act = w_q * w_u / w_2 = 0.4,
    # local densities p_0 = w_2/w_q = 0.5, q_0 = w_2/w_u = 0.25, z_0 = w_1*w_2/(w_q*w_u) = 0.25.
    p_zero_core_dead = np.array([[1.0, 0.0], [0.0, 0.0]])
    p_zero_core_act = _make_binary_gapss(0.25, 0.5, 0.25)
    dd_res = DataDependentPDPSolver(
        [p_zero_core_dead, p_zero_core_act],
        [0.6, 0.4],
        SolverOptions(max_theta=8.0, max_outer=40, restarts=4, seed=0),
    ).solve_two_bucket_balanced()
    print(
        f"GapSS (0.1,0.2,0.1,0.05)     "
        f"DI balanced={di_bal:.4f}  ->  "
        f"DD zero-core balanced={dd_res['balanced_rho']:.4f} "
        f"(cert_rq={dd_res['certified_rho_q']:.4f}, cert_ru={dd_res['certified_rho_u']:.4f}, "
        f"sec={dd_res['runtime_seconds']:.3f})"
    )

    # 2. Multi-bucket 2-tilt convexification benchmark (asymmetric 2-bucket leaf).
    b1 = _make_binary_gapss(0.08, 0.35, 0.075)
    b2 = _make_binary_gapss(0.35, 0.08, 0.075)
    mb_res = DataDependentPDPSolver(
        [b1, b2], [0.5, 0.5], SolverOptions(max_outer=35, restarts=3, seed=1)
    ).solve_two_bucket_balanced()
    print(
        f"2-bucket convexification     "
        f"single-bucket={mb_res['single_bucket_balanced_rho']:.4f}  ->  "
        f"2-bucket AND={mb_res['balanced_rho']:.4f} "
        f"(lambda_block={mb_res['lambda_block']:.3f}, buckets=({mb_res['bucket_1']},{mb_res['bucket_2']}), "
        f"sec={mb_res['runtime_seconds']:.3f})"
    )

    # 3. End-to-end 1-point L2^2 peeling (tuned & universal Sanov) vs. DI-LSF on clustered binary data.
    ds = make_clustered_binary_dataset(
        n_points=1600, d=240, n_clusters=4, active_frac=0.40,
        p_active=0.25, close_flip=0.15, n_queries=40, seed=7,
    )
    X, queries, targets = ds["data"], ds["queries"], ds["targets"]
    p_opts = PeelingOptions(
        n_trees=12, leaf_size=16, eta_drop=0.06, beta_prime=0.08,
        peel_trials=32, universal_mode="sanov", seed=1,
    )

    dd_tuned = KLBallPeelingIndex(X, alphabet_u=2, alphabet_q=2, local_close_fn=ds["local_close_fn"], options=p_opts)
    dd_sanov = KLBallPeelingIndex(X, alphabet_u=2, alphabet_q=2, local_close_fn=None, options=p_opts)
    di_base = DataIndependentLSFIndex(
        X, [ds["global_close"]], [ds["global_far_same"], ds["global_far_ind"]],
        n_trees=12, leaf_size=16, seed=1,
    )

    for label, index in [
        ("1pt-L2 Peeling (tuned)", dd_tuned),
        ("1pt-L2 Peeling (Sanov)", dd_sanov),
        ("DI-LSF baseline", di_base),
    ]:
        hits = 0
        checks = []
        evals = []
        query_start = time.perf_counter()
        for q, tgt in zip(queries, targets):
            found, st = index.query(q, lambda idx, _u, t=int(tgt): idx == t)
            hits += int(found == int(tgt))
            checks.append(st["candidate_checks"])
            evals.append(st["filter_evals"])
        query_seconds = time.perf_counter() - query_start
        print(
            f"{label:28s} recall={100.0 * hits / len(queries):5.1f}%  "
            f"mean_checks={np.mean(checks):6.1f}/{len(X)}  "
            f"mean_filter_evals={np.mean(evals):5.1f}  "
            f"query={1e3 * query_seconds / len(queries):.3f}ms/q  "
            f"build={index.build_seconds:.3f}s"
        )

    # 4. Asymmetric |U|=4, |Q|=3 universal Sanov + continuous 1D FeatureSpacePeelingIndex.
    ds_asym = make_clustered_asymmetric_dataset(
        n_points=1200, d=240, alphabet_u=4, alphabet_q=3, noise_prob=0.10, n_queries=30, seed=5
    )
    idx_asym = KLBallPeelingIndex(ds_asym["data"], 4, 3, local_close_fn=None, options=p_opts)
    a_hits, a_checks, a_evals = 0, [], []
    t0 = time.perf_counter()
    for q, tgt in zip(ds_asym["queries"], ds_asym["targets"]):
        found, st = idx_asym.query(q, lambda idx, _u, t=int(tgt): idx == t)
        a_hits += int(found == int(tgt))
        a_checks.append(st["candidate_checks"])
        a_evals.append(st["filter_evals"])
    a_q = time.perf_counter() - t0
    print(
        f"{'Asym 4x3 (Univ Sanov)':28s} recall={100.0 * a_hits / len(ds_asym['queries']):5.1f}%  "
        f"mean_checks={np.mean(a_checks):6.1f}/{len(ds_asym['data'])}  "
        f"mean_filter_evals={np.mean(a_evals):5.1f}  "
        f"query={1e3 * a_q / len(ds_asym['queries']):.3f}ms/q  "
        f"build={idx_asym.build_seconds:.3f}s"
    )

    ds_cont = make_clustered_continuous_dataset(
        n_points=1200, d=200, n_clusters=4, b_bound=2.5, close_rho=0.85,
        cluster_shift=1.2, n_queries=30, seed=5,
    )
    idx_feat = FeatureSpacePeelingIndex(
        ds_cont["features_u"],
        b_bound=ds_cont["b_bound"],
        options=FeaturePeelingOptions(n_trees=12, leaf_size=16, seed=1),
    )
    c_hits, c_checks, c_evals = 0, [], []
    t0 = time.perf_counter()
    for q, tgt in zip(ds_cont["queries"], ds_cont["targets"]):
        found, st = idx_feat.query(q, lambda idx, _u, t=int(tgt): idx == t)
        c_hits += int(found == int(tgt))
        c_checks.append(st["candidate_checks"])
        c_evals.append(st["filter_evals"])
    c_q = time.perf_counter() - t0
    print(
        f"{'Continuous 1D Feature':28s} recall={100.0 * c_hits / len(ds_cont['queries']):5.1f}%  "
        f"mean_checks={np.mean(c_checks):6.1f}/{len(ds_cont['features_u'])}  "
        f"mean_filter_evals={np.mean(c_evals):5.1f}  "
        f"query={1e3 * c_q / len(ds_cont['queries']):.3f}ms/q  "
        f"build={idx_feat.build_seconds:.3f}s"
    )


def main() -> None:
    rows: List[Dict[str, float | str | int]] = []

    # 1. Structured binary robust family.
    binary_close = [make_binary_correlation(0.80), make_binary_correlation(0.72)]
    binary_far = [make_binary_correlation(0.00), make_binary_correlation(0.12)]
    for seed in range(5):
        rows.append(_run_di("binary-robust", binary_close, binary_far, seed))

    # 2. Gauss-Legendre binned Gaussian families (monotone convergence to 0.2474).
    gaussian_close_5 = [gaussian_grid(0.80, bins=5), gaussian_grid(0.70, bins=5)]
    gaussian_far_5 = [gaussian_grid(0.00, bins=5), gaussian_grid(0.20, bins=5)]
    for seed in range(3):
        rows.append(_run_di("gaussian-grid-5", gaussian_close_5, gaussian_far_5, seed, max_outer=25))
    for bins in (10, 16, 24):
        close_b = [gaussian_grid(0.80, bins=bins), gaussian_grid(0.70, bins=bins)]
        far_b = [gaussian_grid(0.00, bins=bins), gaussian_grid(0.20, bins=bins)]
        rows.append(_run_di(f"gaussian-grid-{bins}", close_b, far_b, 3, max_outer=25, restarts=3))

    # 3. Trade-off endpoints (near-linear space rho_u -> 0 and constant query rho_q -> 0).
    g10_close = [gaussian_grid(0.70, bins=10)]
    g10_far = [gaussian_grid(0.20, bins=10)]
    rows.append(_run_di("gaussian-10-min-ru", g10_close, g10_far, 0, weight_q=0.01, weight_u=0.99))
    rows.append(_run_di("gaussian-10-min-rq", g10_close, g10_far, 0, weight_q=0.99, weight_u=0.01))

    # 4. Sparse zero-support subset search (exact zero at P_close(0, 1) = 0).
    sub_close = [_make_binary_gapss(0.1, 0.2, 0.1)]
    sub_far = [_make_binary_gapss(0.1, 0.2, 0.05)]
    rows.append(_run_di("gapss-subset-sparse", sub_close, sub_far, 0, max_outer=35))

    # 5. Generic asymmetric 8x8 family without special metric or symmetry.
    rng = np.random.default_rng(101)
    p_u = rng.dirichlet(np.ones(8))
    p_q = rng.dirichlet(np.ones(8))
    random_close = [_random_coupling(rng, p_u, p_q, 1.4), _random_coupling(rng, p_u, p_q, 1.0)]
    random_far = [_random_coupling(rng, p_u, p_q, 0.05), _random_coupling(rng, p_u, p_q, -0.25)]
    for seed in range(3):
        rows.append(_run_di("random-8x8", random_close, random_far, seed, max_outer=25))

    # 6. Sampling-noise robustness with out-of-sample evaluation on clean ground truth.
    clean_u = gaussian_close_5[0].sum(axis=1)
    clean_q = gaussian_close_5[0].sum(axis=0)
    for samples in (250, 1000, 4000):
        for seed in range(5):
            local_rng = np.random.default_rng(1000 + samples + seed)
            sampled_close = [_sample_and_balance(x, samples, local_rng, clean_u, clean_q) for x in gaussian_close_5]
            sampled_far = [_sample_and_balance(x, samples, local_rng, clean_u, clean_q) for x in gaussian_far_5]
            rows.append(_run_di(
                f"gaussian-noise-{samples}", sampled_close, sampled_far, seed,
                max_outer=25, restarts=3, true_close=gaussian_close_5, true_far=gaussian_far_5,
            ))

    # 7. True sample-only empirical-quantile oracle benchmark (no norm.cdf) + out-of-sample check.
    uniform = np.ones(8) / 8.0
    true_q_close = [gaussian_quantile_grid(c, bins=8) for c in (0.80, 0.70)]
    true_q_far = [gaussian_quantile_grid(c, bins=8) for c in (0.00, 0.20)]
    for samples in (1000, 5000):
        for seed in range(3):
            local_rng = np.random.default_rng(2000 + samples + seed)
            sampled_close = [
                balance_joint(_sample_gaussian_empirical_quantiles(c, samples, 8, local_rng), uniform, uniform)
                for c in (0.80, 0.70)
            ]
            sampled_far = [
                balance_joint(_sample_gaussian_empirical_quantiles(c, samples, 8, local_rng), uniform, uniform)
                for c in (0.00, 0.20)
            ]
            rows.append(_run_di(
                f"gaussian-oracle-{samples}", sampled_close, sampled_far, seed,
                max_outer=25, restarts=3, true_close=true_q_close, true_far=true_q_far,
            ))

    output_dir = os.path.join(os.path.dirname(__file__), "data")
    os.makedirs(output_dir, exist_ok=True)
    output_path = os.path.join(output_dir, "practical_pdp_benchmark.csv")
    fields = list(rows[0].keys())
    with open(output_path, "w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=fields)
        writer.writeheader()
        writer.writerows(rows)
    _summarize(rows)
    print(f"\nWrote {len(rows)} runs to {output_path}")
    _run_dd_peeling_summary()


if __name__ == "__main__":
    main()
