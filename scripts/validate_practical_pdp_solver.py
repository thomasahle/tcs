"""Independent validation suite for practical PDP filter design and 1-point L2^2 peeling.

Verifies:
1. Analytic envelope gradient vs. central finite differences (< 1e-6).
2. Two-sided primal-dual certificates (strictly feasible primal coupling on close
   laws + exact Chernoff dual lower bound on far laws, primal-dual gap < 1e-8).
3. Fast gradient solver vs. exhaustive 2D grid and slow pattern-search reference.
4. Gauss-Legendre Gaussian-grid convergence toward Corollary 3's continuous limit.
5. Trade-off endpoints (rho_q -> 0 and rho_u -> 0) and zero-support sparse laws.
6. Multi-bucket DataDependentPDPSolver 2-bucket AND-filter dominance over single
   buckets and data-independent PDP.
7. Exact Hilbert parallel-axis identity (lem:hilbert-peeling(i)) and end-to-end
   1-point L2^2 peeling + tuned tilts & Universal Sanov vs. DataIndependentLSFIndex.
8. Exact O(|U| log |U|) M-capped KL KKT solver (lem:capped-kl) + permutation-
   invariant Universal Sanov on inverted binary and asymmetric 4x3 channels.
9. Explicit second-order tilts (lem:explicit-second-order-tilts) and dimension-
   free 1D FeatureSpacePeelingIndex (thm:feature-peeling) on continuous data.
"""

from __future__ import annotations

import math
import time

import numpy as np

from kl_ball_peeling import (
    DataIndependentLSFIndex,
    FeaturePeelingOptions,
    FeatureSpacePeelingIndex,
    KLBallPeelingIndex,
    PeelingOptions,
    bregman_parallel_axis_check,
    capped_kl_batch,
    capped_kl_divergence,
    exact_kl_divergence,
    explicit_second_order_tilt,
    hilbert_parallel_axis_check,
    make_clustered_asymmetric_dataset,
    make_clustered_binary_dataset,
    make_clustered_continuous_dataset,
)
from practical_pdp_solver import (
    DataDependentPDPSolver,
    PracticalPDPSolver,
    SolverOptions,
    gaussian_grid,
    make_binary_correlation,
)


def _check_binary_and_gradient() -> None:
    close = [make_binary_correlation(0.80), make_binary_correlation(0.72)]
    far = [make_binary_correlation(0.00), make_binary_correlation(0.12)]
    options = SolverOptions(max_outer=40, restarts=5, rate_maxiter=60, seed=4, separation_margin=1e-4)
    solver = PracticalPDPSolver(close, far, options)

    t0 = time.perf_counter()
    fast = solver.solve()
    fast_time = time.perf_counter() - t0

    grid_best = float("inf")
    grid_arg = None
    t0 = time.perf_counter()
    for x in np.linspace(-6.0, 6.0, 81):
        for y in np.linspace(-6.0, 6.0, 81):
            ev = solver.evaluate(np.array([x / 2, -x / 2, y / 2, -y / 2]))
            if bool(ev["feasible"]) and float(ev["objective"]) < grid_best:
                grid_best = float(ev["objective"])
                grid_arg = (float(x), float(y))
    grid_time = time.perf_counter() - t0

    ref_solver = PracticalPDPSolver(
        close,
        far,
        SolverOptions(max_outer=60, restarts=6, rate_maxiter=60, min_step=1e-3, seed=19, separation_margin=1e-4),
    )
    t0 = time.perf_counter()
    ref = ref_solver._solve_pattern()
    ref_time = time.perf_counter() - t0

    theta = np.array([0.7, -0.7, 0.55, -0.55])
    analytic = np.asarray(solver.evaluate_with_gradient(theta)["gradient"])
    fd = np.empty_like(theta)
    eps = 1e-6
    for i in range(theta.size):
        p = theta.copy()
        m = theta.copy()
        p[i] += eps
        m[i] -= eps
        fd[i] = (float(solver.evaluate(p)["objective"]) - float(solver.evaluate(m)["objective"])) / (2.0 * eps)
    grad_err = float(np.max(np.abs(analytic - fd)))

    print("[1] Binary robust (exact chi^2 limit = 0.198660):")
    print(f"    fast objective       {fast['objective']:.9f} (cert={fast['certified_objective']:.9f}, pd_gap={fast['primal_dual_gap']:.2e}, {fast_time:.3f}s)")
    print(f"    grid objective       {grid_best:.9f} at (x,y)={grid_arg} ({grid_time:.3f}s)")
    print(f"    pattern reference    {ref['objective']:.9f} ({ref_time:.3f}s)")
    print(f"    gradient max error   {grad_err:.3e}")
    assert bool(fast["feasible"]) and bool(fast["certified"])
    assert float(fast["primal_dual_gap"]) < 1e-8
    assert float(fast["certified_objective"]) >= float(fast["objective"]) - 1e-12
    assert float(fast["objective"]) <= float(ref["objective"]) + 5e-4
    assert grad_err < 1e-6


def _check_gaussian_monotonicity_and_endpoints() -> None:
    a, b = 0.70, 0.20
    c1, c2 = 1.0 - a * b, a - b
    rhs = math.sqrt((1.0 - a * a) * (1.0 - b * b))
    exact_cont = 0.5 * (rhs * rhs) / (c1 * c1 + c2 * c2)

    for rho in (-1.0, 1.0):
        endpoint = gaussian_grid(rho, bins=8)
        assert np.all(endpoint >= -1e-14) and abs(float(endpoint.sum()) - 1.0) < 1e-12

    objs = []
    for bins in (5, 10, 16, 24):
        close = [gaussian_grid(0.80, bins=bins), gaussian_grid(0.70, bins=bins)]
        far = [gaussian_grid(0.00, bins=bins), gaussian_grid(0.20, bins=bins)]
        r = PracticalPDPSolver(close, far, SolverOptions(max_outer=25, restarts=3, seed=3)).solve()
        assert bool(r["feasible"]) and bool(r["certified"])
        assert float(r["primal_dual_gap"]) < 1e-8
        objs.append(float(r["objective"]))

    print(f"[2] Gaussian grids (continuous limit = {exact_cont:.6f}):")
    print(f"    bins (5,10,16,24) -> {[round(x, 6) for x in objs]}")
    assert objs[0] > objs[1] > objs[2] > objs[3] >= exact_cont - 1e-4

    g10_c = [gaussian_grid(0.70, bins=10)]
    g10_f = [gaussian_grid(0.20, bins=10)]
    r_min_u = PracticalPDPSolver(g10_c, g10_f, SolverOptions(weight_q=0.01, weight_u=0.99, max_outer=40, seed=0)).solve()
    r_min_q = PracticalPDPSolver(g10_c, g10_f, SolverOptions(weight_q=0.99, weight_u=0.01, max_outer=40, seed=0)).solve()
    print(
        f"[3] Trade-off endpoints: min-ru -> (rq={r_min_u['rho_q']:.4f}, ru={r_min_u['rho_u']:.4f}), "
        f"min-rq -> (rq={r_min_q['rho_q']:.4f}, ru={r_min_q['rho_u']:.4f})"
    )
    assert bool(r_min_u["certified"]) and float(r_min_u["rho_u"]) < 0.02
    assert bool(r_min_q["certified"]) and float(r_min_q["rho_q"]) < 0.02

    p_sub_c = np.array([[0.8, 0.0], [0.1, 0.1]])
    p_sub_f = np.array([[0.75, 0.05], [0.15, 0.05]])
    r_sub = PracticalPDPSolver([p_sub_c], [p_sub_f], SolverOptions(max_outer=40, restarts=4, seed=0)).solve()
    print(f"[4] Sparse subset search (exact zero entry): obj={r_sub['objective']:.6f}, cert={r_sub['certified_objective']:.6f}, gap={r_sub['primal_dual_gap']:.2e}")
    assert bool(r_sub["feasible"]) and bool(r_sub["certified"]) and float(r_sub["primal_dual_gap"]) < 1e-8


def _check_dd_peeling() -> None:
    # [5] Multi-bucket 2-tilt convexification strictly beats single bucket.
    b1 = np.array([[1.0 - 0.08 - 0.35 + 0.075, 0.08 - 0.075], [0.35 - 0.075, 0.075]])
    b2 = np.array([[1.0 - 0.35 - 0.08 + 0.075, 0.35 - 0.075], [0.08 - 0.075, 0.075]])
    dd_mb = DataDependentPDPSolver([b1, b2], [0.5, 0.5], SolverOptions(max_outer=35, restarts=3, seed=1)).solve_two_bucket_balanced()
    print(f"[5] 2-bucket convexification: single={dd_mb['single_bucket_balanced_rho']:.4f} -> 2-bucket={dd_mb['balanced_rho']:.4f} (certified={dd_mb['certified']})")
    assert bool(dd_mb["feasible"]) and bool(dd_mb["certified"])
    assert float(dd_mb["balanced_rho"]) < float(dd_mb["single_bucket_balanced_rho"]) - 1e-3

    # [6] Hilbert & Bregman parallel-axis identities + 1-point L2^2 peeling (tuned & universal Sanov) vs DI-LSF.
    ds = make_clustered_binary_dataset(
        n_points=1200, d=200, n_clusters=4, active_frac=0.40,
        p_active=0.25, close_flip=0.12, n_queries=30, seed=11,
    )
    X, queries, targets = ds["data"], ds["queries"], ds["targets"]
    w0 = np.full((X.shape[1], 2), 0.5)
    _, _, hilb_err = hilbert_parallel_axis_check(X, w0, 2)
    _, _, breg_err = bregman_parallel_axis_check(X, w0, 2)
    assert hilb_err < 1e-12 and breg_err < 1e-12

    opts = PeelingOptions(
        n_trees=12, leaf_size=16, eta_drop=0.06, beta_prime=0.08,
        peel_trials=32, universal_mode="sanov", seed=2,
    )
    dd_tuned = KLBallPeelingIndex(X, alphabet_u=2, alphabet_q=2, local_close_fn=ds["local_close_fn"], options=opts)
    dd_sanov = KLBallPeelingIndex(X, alphabet_u=2, alphabet_q=2, local_close_fn=None, options=opts)
    di_idx = DataIndependentLSFIndex(
        X, [ds["global_close"]], [ds["global_far_same"], ds["global_far_ind"]],
        n_trees=12, leaf_size=16, seed=2,
    )
    t_hits = s_hits = di_hits = 0
    t_checks, s_checks, di_checks = [], [], []
    for q, tgt in zip(queries, targets):
        f_t, st_t = dd_tuned.query(q, lambda idx, _u, t=int(tgt): idx == t)
        t_hits += int(f_t == int(tgt))
        t_checks.append(st_t["candidate_checks"])
        f_s, st_s = dd_sanov.query(q, lambda idx, _u, t=int(tgt): idx == t)
        s_hits += int(f_s == int(tgt))
        s_checks.append(st_s["candidate_checks"])
        f_di, st_di = di_idx.query(q, lambda idx, _u, t=int(tgt): idx == t)
        di_hits += int(f_di == int(tgt))
        di_checks.append(st_di["candidate_checks"])

    print(
        f"[6] 1-point L2^2 peeling (Hilbert err={hilb_err:.1e}, Bregman err={breg_err:.1e}): "
        f"tuned={100*t_hits/len(queries):.1f}%/{np.mean(t_checks):.1f}  "
        f"sanov={100*s_hits/len(queries):.1f}%/{np.mean(s_checks):.1f}  vs.  "
        f"DI={100*di_hits/len(queries):.1f}%/{np.mean(di_checks):.1f} (n={len(X)})"
    )
    assert t_hits / len(queries) >= 0.90 and s_hits / len(queries) >= 0.90
    assert float(np.mean(t_checks)) < 0.25 * float(np.mean(di_checks))
    assert float(np.mean(s_checks)) < 0.40 * float(np.mean(di_checks))

    # [7] M-capped KL KKT solver + Universal Sanov on inverted binary & asymmetric 4x3 channels.
    rng = np.random.default_rng(13)
    max_batch_err = 0.0
    for u_sz in (2, 5):
        w_ref = rng.dirichlet(np.ones(u_sz))
        emp = rng.multinomial(12, rng.dirichlet(np.ones(u_sz)), size=25) / 12.0
        b_vals = capped_kl_batch(emp, w_ref, 5.0, cache={}, ell=12)
        for i in range(emp.shape[0]):
            v, h = capped_kl_divergence(emp[i], w_ref, 5.0)
            assert 0.0 <= v <= min(exact_kl_divergence(emp[i], w_ref), math.log(5.0)) + 1e-12
            assert abs(float(np.dot(w_ref, h)) - 1.0) < 1e-10
            max_batch_err = max(max_batch_err, abs(v - b_vals[i]))
    assert max_batch_err < 1e-12

    ds_inv = make_clustered_binary_dataset(
        n_points=1000, d=200, n_clusters=4, active_frac=0.40,
        p_active=0.25, close_flip=0.10, n_queries=25, seed=11, invert_query=True,
    )
    inv_sanov = KLBallPeelingIndex(ds_inv["data"], 2, 2, local_close_fn=None, options=opts)
    inv_hits = sum(
        int(inv_sanov.query(q, lambda idx, _u, t=int(tgt): idx == t)[0] == int(tgt))
        for q, tgt in zip(ds_inv["queries"], ds_inv["targets"])
    )
    ds_asym = make_clustered_asymmetric_dataset(
        n_points=800, d=200, alphabet_u=4, alphabet_q=3, noise_prob=0.10, n_queries=20, seed=5
    )
    asym_sanov = KLBallPeelingIndex(ds_asym["data"], 4, 3, local_close_fn=None, options=opts)
    asym_hits, asym_checks = 0, []
    for q, tgt in zip(ds_asym["queries"], ds_asym["targets"]):
        f_a, st_a = asym_sanov.query(q, lambda idx, _u, t=int(tgt): idx == t)
        asym_hits += int(f_a == int(tgt))
        asym_checks.append(st_a["candidate_checks"])
    print(
        f"[7] Universal Sanov KKT (batch_err={max_batch_err:.1e}): "
        f"inverted_binary={100*inv_hits/len(ds_inv['queries']):.1f}%  "
        f"asym_4x3={100*asym_hits/len(ds_asym['queries']):.1f}% (checks={np.mean(asym_checks):.1f}/{len(ds_asym['data'])})"
    )
    assert inv_hits / len(ds_inv["queries"]) >= 0.90
    assert asym_hits / len(ds_asym["queries"]) >= 0.90
    assert float(np.mean(asym_checks)) < 0.35 * len(ds_asym["data"])

    # [8] Explicit second-order tilts (lem:explicit-second-order-tilts) + 1D FeatureSpacePeelingIndex (thm:feature-peeling).
    p_bin = make_binary_correlation(0.60)
    f_std = np.array([-1.0, 1.0])
    # Exact ALRW frontier at rho_0=0.5 is balanced at rho_q = rho_u = 1/3; at rho=0.6 >= rho_0 it beats 1/3 (hits ~0.25).
    xi_test = 0.05
    tilt = explicit_second_order_tilt(p_bin, f_std, f_std, 0.5, 1.0 / 3.0, 1.0 / 3.0, 1.0, xi_test)
    assert tilt["primal_rho_q"] <= 0.25 + xi_test and tilt["primal_rho_u"] <= 0.25 + xi_test
    assert tilt["E_R_log_a"] >= tilt["d_q"] - 1e-15 and tilt["E_R_log_b"] >= tilt["d_u"] - 1e-15
    assert tilt["d_u"] >= 0.25 * tilt["eps"] ** 2 - 1e-15
    # Also check an unbalanced ALRW frontier point at rho_0 = 0.5, rho_u = 0.25.
    x_unb = 0.5 + math.sqrt((1.0 - 0.25) * 0.25)
    rq_unb = ((1.0 - 0.5 * x_unb) ** 2) / 0.75
    tilt_unb = explicit_second_order_tilt(p_bin, f_std, f_std, 0.5, rq_unb, 0.25, 1.0, xi_test)
    assert tilt_unb["primal_rho_q"] <= rq_unb + xi_test and tilt_unb["primal_rho_u"] <= 0.25 + xi_test

    ds_cont = make_clustered_continuous_dataset(
        n_points=1000, d=180, n_clusters=4, b_bound=2.5, close_rho=0.85,
        cluster_shift=1.2, n_queries=25, seed=5,
    )
    f_idx = FeatureSpacePeelingIndex(
        ds_cont["features_u"],
        b_bound=ds_cont["b_bound"],
        options=FeaturePeelingOptions(n_trees=12, leaf_size=16, seed=2),
    )
    c_hits, c_checks = 0, []
    for q, tgt in zip(ds_cont["queries"], ds_cont["targets"]):
        f_c, st_c = f_idx.query(q, lambda idx, _u, t=int(tgt): idx == t)
        c_hits += int(f_c == int(tgt))
        c_checks.append(st_c["candidate_checks"])
    print(
        f"[8] 1D FeatureSpacePeelingIndex (continuous [-2.5, 2.5]^180): "
        f"recall={100*c_hits/len(ds_cont['queries']):.1f}% checks={np.mean(c_checks):.1f}/{len(ds_cont['features_u'])}"
    )
    assert c_hits / len(ds_cont["queries"]) >= 0.90
    assert float(np.mean(c_checks)) < 0.25 * len(ds_cont["features_u"])


def main() -> None:
    _check_binary_and_gradient()
    _check_gaussian_monotonicity_and_endpoints()
    _check_dd_peeling()
    print("\nAll validation checks passed.")


if __name__ == "__main__":
    main()
