"""Pytest suite for upgraded 1-point L2^2-ball peeling, M-capped Sanov KL,
explicit second-order tilts, and an experimental continuous-data utility.

Covers all new algorithmic components matching Appendices F--G of
``dnns.tex``:
- Lemma ``lem:capped-kl``: exact O(|U| log |U|) KKT solver vs. SciPy SLSQP,
  edge cases (zero-mass w, zero-mass T, nu=0 saturation, flat plateaus), and
  exact agreement with ``capped_kl_batch``.
- Lemma ``lem:hilbert-peeling``: exact parallel-axis identity and 1-point
  L2^2-ball finding (no Laplace smoothing, no multi-sample beta^{-m} blowup).
- Lemma ``lem:explicit-second-order-tilts``: explicit single-atom tilts with
  M_tilt=2, Lambda=1 across random correlations including exact rho=1.
- Theorem ``thm:kl-peeling``: 1-point L2^2 peeling + Universal Sanov filters on
  clustered binary, inverted binary (Q = 1 - U), and asymmetric |U|=4, |Q|=3
  channels, plus backward compatibility with legacy KL-ball peeling.
- Experimental continuous-data utility and equiprobable B-bin Gaussian
  sanity checks (1 - v_B < 5/B, M_B <= sqrt(2 log B)).
"""

from __future__ import annotations

import math
from pathlib import Path
import sys

import numpy as np
import pytest
from scipy.optimize import minimize
from scipy.stats import norm

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from kl_ball_peeling import (  # noqa: E402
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
    find_dense_l2_ball,
    hilbert_parallel_axis_check,
    l2_onehot_radii,
    make_clustered_asymmetric_dataset,
    make_clustered_binary_dataset,
    make_clustered_continuous_dataset,
)


def _slsqp_capped_kl(t_dist: np.ndarray, w_dist: np.ndarray, m_cap: float) -> float:
    """Reference numerical optimizer for D(T || w)^{(M)} via SciPy SLSQP."""
    t = np.asarray(t_dist, dtype=float)
    w = np.asarray(w_dist, dtype=float)
    supp_w = w > 0.0
    extra = float(np.sum(t[(~supp_w) & (t > 0.0)])) * math.log(m_cap)
    w_s = w[supp_w]
    t_s = t[supp_w]
    if w_s.size == 0:
        return extra
    w_s = w_s / float(w_s.sum())

    def obj(h: np.ndarray) -> float:
        pos = t_s > 0.0
        return -float(np.sum(t_s[pos] * np.log(np.maximum(h[pos], 1e-300))))

    def jac(h: np.ndarray) -> np.ndarray:
        g = np.zeros_like(h)
        pos = t_s > 0.0
        g[pos] = -t_s[pos] / np.maximum(h[pos], 1e-300)
        return g

    res = minimize(
        obj,
        np.ones_like(w_s),
        jac=jac,
        method="SLSQP",
        bounds=[(1.0 / m_cap, m_cap)] * w_s.size,
        constraints=[{"type": "eq", "fun": lambda h: float(np.dot(w_s, h) - 1.0), "jac": lambda _h: w_s}],
        options={"ftol": 1e-13, "maxiter": 400},
    )
    assert res.success, f"SLSQP failed: {res.message}"
    return max(0.0, -float(res.fun) + extra)


def test_capped_kl_kkt_matches_slsqp_and_edge_cases() -> None:
    rng = np.random.default_rng(42)

    # 1. Random interior/boundary distributions across |U| in {2, 3, 5, 8} and M in {2, 4, 10}.
    for u_size in (2, 3, 5, 8):
        for m_cap in (2.0, 4.0, 10.0):
            for _ in range(8):
                w = rng.dirichlet(np.full(u_size, 0.7))
                t = rng.dirichlet(np.full(u_size, 0.4))
                val, h_star = capped_kl_divergence(t, w, m_cap)
                ref = _slsqp_capped_kl(t, w, m_cap)
                assert abs(val - ref) < 1e-7, f"u={u_size}, M={m_cap}: {val} vs {ref}"
                assert np.all(h_star >= 1.0 / m_cap - 1e-12)
                assert np.all(h_star <= m_cap + 1e-12)
                assert abs(float(np.dot(w, h_star)) - 1.0) < 1e-10
                assert 0.0 <= val <= min(exact_kl_divergence(t, w), math.log(m_cap)) + 1e-12

    # 2. Saturation case g(0^+) <= 1 (nu = 0) & disjoint support (T(supp(w)) = 0).
    for t, w, m_cap in [
        (np.array([1.0, 0.0]), np.array([0.05, 0.95]), 2.0),  # g(0^+) = 0.575 <= 1
        (np.array([0.0, 0.0, 1.0]), np.array([0.5, 0.5, 0.0]), 3.0),  # S_+ = empty
        (np.array([0.5, 0.5, 0.0]), np.array([0.5, 0.5, 0.0]), 4.0),  # T == w -> 0
    ]:
        val, h_star = capped_kl_divergence(t, w, m_cap)
        ref = _slsqp_capped_kl(t, w, m_cap)
        assert abs(val - ref) < 1e-8
        assert abs(float(np.dot(w, h_star)) - 1.0) < 1e-10
        assert np.all(h_star >= 1.0 / m_cap - 1e-12) and np.all(h_star <= m_cap + 1e-12)

    # 3. Exact agreement between capped_kl_batch and capped_kl_divergence.
    for u_size in (2, 4, 6):
        w = rng.dirichlet(np.ones(u_size))
        counts = rng.multinomial(12, rng.dirichlet(np.ones(u_size)), size=50)
        emp = counts / 12.0
        cache: dict[tuple[int, ...], float] = {}
        batch_vals = capped_kl_batch(emp, w, 5.0, cache=cache, ell=12)
        for i in range(emp.shape[0]):
            exact_val, _ = capped_kl_divergence(emp[i], w, 5.0)
            assert abs(batch_vals[i] - exact_val) < 1e-12


def test_hilbert_parallel_axis_and_1pt_ball_peeling() -> None:
    rng = np.random.default_rng(7)
    for u_size in (2, 4):
        n, d = 400, 120
        data = rng.integers(0, u_size, size=(n, d))
        w = rng.dirichlet(np.ones(u_size), size=d)
        lhs, rhs, err = hilbert_parallel_axis_check(data, w, u_size)
        assert err < 1e-12, f"Hilbert parallel-axis error {err} (lhs={lhs}, rhs={rhs})"

        # Root uniform sphere identity: R_2(u, Unif) == 1 - 1/|U| for every u.
        w0 = np.full((d, u_size), 1.0 / u_size)
        r0_vals = l2_onehot_radii(data, w0)
        assert np.max(np.abs(r0_vals - (1.0 - 1.0 / u_size))) < 1e-12

    # Planted dense cluster must be found by 1-point L2^2 peeling with zero smoothing.
    ds = make_clustered_binary_dataset(n_points=600, d=160, n_clusters=4, seed=3)
    X = ds["data"]
    w0 = np.full((X.shape[1], 2), 0.5)
    res = find_dense_l2_ball(
        X, w0, radius=0.5, eta_drop=0.06, beta_prime=0.08, n_trials=32, alphabet_size=2, rng=rng
    )
    assert res is not None
    mask, new_w, new_rad = res
    assert int(mask.sum()) >= int(0.08 * len(X))
    assert new_rad <= 0.5 - 0.06 + 1e-9
    # Center stays in simplex Delta(U)^d automatically.
    assert np.all(new_w >= -1e-12) and np.max(np.abs(new_w.sum(axis=1) - 1.0)) < 1e-12


def test_explicit_second_order_tilts_lemma() -> None:
    rng = np.random.default_rng(19)
    for _ in range(40):
        u_size = int(rng.integers(2, 6))
        q_size = int(rng.integers(2, 6))
        p = rng.dirichlet(np.ones(u_size * q_size)).reshape(u_size, q_size)
        pu = p.sum(axis=1)
        pq = p.sum(axis=0)
        raw_f = rng.normal(size=u_size)
        raw_g = rng.normal(size=q_size)
        f = raw_f - float(np.dot(pu, raw_f))
        g = raw_g - float(np.dot(pq, raw_g))
        sf = math.sqrt(float(np.dot(pu, f * f)))
        sg = math.sqrt(float(np.dot(pq, g * g)))
        if sf < 1e-3 or sg < 1e-3:
            continue
        f /= sf
        g /= sg
        rho = float(np.sum(p * np.outer(f, g)))
        if rho < 0.0:
            g = -g
            rho = -rho
        if rho < 0.15 or rho > 0.99:
            continue
        rho_0 = float(rng.uniform(0.1, rho))
        x = float(rng.uniform(rho_0, 1.0 / rho_0))
        rho_q = (1.0 - rho_0 * x) ** 2 / (1.0 - rho_0 * rho_0)
        rho_u = (x - rho_0) ** 2 / (1.0 - rho_0 * rho_0)
        b_bound = max(1.0, float(np.max(np.abs(f))), float(np.max(np.abs(g))))
        xi = float(rng.uniform(0.02, 0.20))

        out = explicit_second_order_tilt(p, f, g, rho_0, rho_q, rho_u, b_bound, xi)
        assert np.all(out["a_eps"] >= 0.5) and np.all(out["a_eps"] <= 2.0)
        assert np.all(out["b_eps"] >= 0.5) and np.all(out["b_eps"] <= 2.0)
        assert np.all(out["R_eps"] >= -1e-15)
        assert abs(float(np.sum(out["R_eps"])) - 1.0) < 1e-12
        assert 0.0 <= out["mu_q"] <= 1.0 and 0.0 <= out["mu_u"] <= 1.0
        assert out["d_u"] >= 0.25 * out["eps"] ** 2 - 1e-15
        assert out["E_R_log_a"] >= out["d_q"] - 1e-14
        assert out["E_R_log_b"] >= out["d_u"] - 1e-14
        assert out["primal_D_R_P"] - out["dual_lower_bound"] <= 2.0 * xi * out["d_u"] + 1e-14
        assert out["primal_rho_q"] <= rho_q + xi + 1e-10
        assert out["primal_rho_u"] <= rho_u + xi + 1e-10

    # Exact rho == 1 boundary case (identity binary channel).
    p_id = np.array([[0.4, 0.0], [0.0, 0.6]])
    f_id = np.array([-math.sqrt(0.6 / 0.4), math.sqrt(0.4 / 0.6)])
    out_id = explicit_second_order_tilt(p_id, f_id, f_id, 0.5, 0.25, 0.25, 2.0, 0.05)
    assert out_id["primal_rho_q"] <= 0.25 + 0.05
    assert out_id["primal_rho_u"] <= 0.25 + 0.05


def test_end_to_end_1pt_l2_and_universal_sanov_binary_and_inverted() -> None:
    ds = make_clustered_binary_dataset(
        n_points=1000, d=200, n_clusters=4, active_frac=0.40,
        p_active=0.25, close_flip=0.12, n_queries=25, seed=11,
    )
    X, queries, targets = ds["data"], ds["queries"], ds["targets"]
    opts = PeelingOptions(
        n_trees=12, leaf_size=16, eta_drop=0.06, beta_prime=0.08,
        peel_trials=32, universal_mode="sanov", seed=2,
    )
    tuned = KLBallPeelingIndex(X, 2, 2, local_close_fn=ds["local_close_fn"], options=opts)
    sanov = KLBallPeelingIndex(X, 2, 2, local_close_fn=None, options=opts)
    di = DataIndependentLSFIndex(
        X, [ds["global_close"]], [ds["global_far_same"], ds["global_far_ind"]],
        n_trees=12, leaf_size=16, seed=2,
    )

    tuned_hits, tuned_checks = 0, []
    sanov_hits, sanov_checks = 0, []
    di_checks = []
    di_hits = 0
    for q, tgt in zip(queries, targets):
        f1, s1 = tuned.query(q, lambda i, _u, t=int(tgt): i == t)
        tuned_hits += int(f1 == int(tgt))
        tuned_checks.append(s1["candidate_checks"])
        f2, s2 = sanov.query(q, lambda i, _u, t=int(tgt): i == t)
        sanov_hits += int(f2 == int(tgt))
        sanov_checks.append(s2["candidate_checks"])
        f3, s3 = di.query(q, lambda i, _u, t=int(tgt): i == t)
        di_hits += int(f3 == int(tgt))
        di_checks.append(s3["candidate_checks"])

    assert tuned_hits / len(queries) >= 0.92
    assert sanov_hits / len(queries) >= 0.92
    assert di_hits / len(queries) >= 0.88
    assert float(np.mean(tuned_checks)) < 0.10 * len(X)
    assert float(np.mean(sanov_checks)) < 0.30 * len(X)
    assert tuned.tree_stats()["space_expansion"] < 25.0

    # Inverted channel (Q = 1 - U on active coordinates): Universal Sanov recovers >= 90%,
    # while legacy identity symbol_dict collapses.
    ds_inv = make_clustered_binary_dataset(
        n_points=1000, d=200, n_clusters=4, active_frac=0.40,
        p_active=0.25, close_flip=0.10, n_queries=25, seed=11, invert_query=True,
    )
    sanov_inv = KLBallPeelingIndex(ds_inv["data"], 2, 2, local_close_fn=None, options=opts)
    inv_hits = sum(
        int(sanov_inv.query(q, lambda i, _u, t=int(tgt): i == t)[0] == int(tgt))
        for q, tgt in zip(ds_inv["queries"], ds_inv["targets"])
    )
    assert inv_hits / len(ds_inv["queries"]) >= 0.90

    # Legacy Bregman identity & kl_msample mode still work cleanly.
    _, _, breg_err = bregman_parallel_axis_check(X, np.full((X.shape[1], 2), 0.5), 2)
    assert breg_err < 1e-12
    legacy_opts = PeelingOptions(
        n_trees=8, leaf_size=16, peel_geometry="kl_msample", eta_drop=0.10,
        beta_prime=0.08, sample_size=8, peel_trials=20, seed=2,
    )
    legacy = KLBallPeelingIndex(X, 2, 2, local_close_fn=ds["local_close_fn"], options=legacy_opts)
    leg_hits = sum(
        int(legacy.query(q, lambda i, _u, t=int(tgt): i == t)[0] == int(tgt))
        for q, tgt in zip(queries[:15], targets[:15])
    )
    assert leg_hits / 15.0 >= 0.85


def test_universal_sanov_asymmetric_multialphabet() -> None:
    ds = make_clustered_asymmetric_dataset(
        n_points=800, d=200, alphabet_u=4, alphabet_q=3,
        n_clusters=4, active_frac=0.45, noise_prob=0.10, n_queries=20, seed=5,
    )
    opts = PeelingOptions(
        n_trees=10, leaf_size=16, eta_drop=0.06, beta_prime=0.08,
        peel_trials=32, universal_mode="sanov", seed=2,
    )
    idx = KLBallPeelingIndex(ds["data"], alphabet_u=4, alphabet_q=3, local_close_fn=None, options=opts)
    hits, checks = 0, []
    for q, tgt in zip(ds["queries"], ds["targets"]):
        f, st = idx.query(q, lambda i, _u, t=int(tgt): i == t)
        hits += int(f == int(tgt))
        checks.append(st["candidate_checks"])
    assert hits / len(ds["queries"]) >= 0.90
    assert float(np.mean(checks)) < 0.35 * len(ds["data"])


def test_feature_space_peeling_continuous_and_quantized_gaussian_bounds() -> None:
    # 1. Verify the analytic Gaussian-bin sanity bounds:
    #    M_B <= sqrt(2 log B) and 1 - v_B < 5 / B for all B >= 4.
    for b_bins in (8, 32, 128, 512):
        edges = norm.ppf(np.linspace(0.0, 1.0, b_bins + 1))
        phi = norm.pdf(edges)
        means = b_bins * (phi[:-1] - phi[1:])
        v_b = float(np.mean(means * means))
        m_b = float(np.max(np.abs(means)))
        assert 1.0 - v_b < 5.0 / b_bins
        assert m_b <= math.sqrt(2.0 * math.log(b_bins)) + 1e-12

    # 2. End-to-end experimental FeatureSpacePeelingIndex on continuous bounded vectors in [-B, B]^d.
    ds = make_clustered_continuous_dataset(
        n_points=900, d=180, n_clusters=4, b_bound=2.5,
        close_rho=0.85, cluster_shift=1.2, n_queries=20, seed=5,
    )
    idx = FeatureSpacePeelingIndex(
        ds["features_u"],
        b_bound=ds["b_bound"],
        options=FeaturePeelingOptions(n_trees=12, leaf_size=16, seed=2),
    )
    hits, checks = 0, []
    for q, tgt in zip(ds["queries"], ds["targets"]):
        f, st = idx.query(q, lambda i, _u, t=int(tgt): i == t)
        hits += int(f == int(tgt))
        checks.append(st["candidate_checks"])
    assert hits / len(ds["queries"]) >= 0.90
    assert float(np.mean(checks)) < 0.25 * len(ds["features_u"])
