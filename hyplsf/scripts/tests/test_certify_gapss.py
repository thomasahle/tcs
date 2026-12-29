"""Fast checks of the certifier `certify_gapss.py` and of the closed forms it is compared with.

The full certification runs take minutes; here only single theta intervals are
certified, and a target below the true value is checked to fail.
"""

from __future__ import annotations

import math
from pathlib import Path
import sys

import numpy as np
import pytest

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import approx_ov  # noqa: E402
import certify_gapss as cert  # noqa: E402
import gapss_condensed as cond  # noqa: E402

JACCARD = cond.jaccard_instance(0.001, 0.5, 0.1)


def test_interval_certifies_above_the_true_value() -> None:
    """Near the worst angle, 0.228 exceeds the family value 0.2184 and certifies."""
    out = cert.certify_interval(JACCARD, 0.228, 0.600, 0.602)
    assert out is not None
    lu, lq, mu = out["multipliers"]
    wq, wu, w1, w2 = JACCARD
    assert lu * wu + lq * wq + mu * w2 < w1


def test_interval_fails_below_the_true_value() -> None:
    """0.20 is below the adversary's value 0.2184 at its worst angle: no certificate."""
    assert cert.certify_interval(JACCARD, 0.20, 0.600, 0.602) is None


def test_certificate_does_not_depend_on_density() -> None:
    """The dual condition only involves the ratios w_q : w_u : w_1 : w_2."""
    out = cert.certify_interval(JACCARD, 0.228, 0.600, 0.602)
    lu, lq, mu = out["multipliers"]
    for w in (1e-5, 0.01, 0.3):
        wq, wu, w1, w2 = cond.jaccard_instance(w, 0.5, 0.1)
        assert lu * wu + lq * wq + mu * w2 < w1


def test_degenerate_tests_are_rejected() -> None:
    """A test with (x - 1)(y - 1) = 0 would pass cells unchecked."""
    with pytest.raises(ValueError):
        cert.Bounds([(-1.0, 0.0)], s=1.3, r=4.0)
    with pytest.raises(ValueError):
        cert.Bounds([(1.0, -0.5)], s=1.3, r=4.0)


def test_cell_bounds_dominate_point_values() -> None:
    """The outward-rounded cell bound strictly dominates point values (checked in 60-digit Decimal)."""
    from decimal import Decimal
    from fractions import Fraction

    tests = [(2.0, 3.0), (-1.5, -2.0), (0.4, 0.1)]
    bounds = cert.Bounds(tests, s=1.3, r=4.0)
    rng = np.random.default_rng(0)
    p1, q1 = rng.uniform(0, 0.9, 500), rng.uniform(0, 0.9, 500)
    p2, q2 = p1 + rng.uniform(0, 0.1, 500), q1 + rng.uniform(0, 0.1, 500)
    t = rng.uniform(0, 1, 500)
    p, q = p1 + t * (p2 - p1), q1 + (1 - t) * (q2 - q1)
    rig = bounds.cell_upper_rigorous(p1, p2, q1, q2)
    assert np.all(rig >= bounds.at(p, q) - 1e-12)
    # Exact 60-digit Decimal point verification on 40 random points (zero tolerance!)
    s_d = cert._frac_to_dec(Fraction(1.3), cert._CTX_UP)
    r_d = cert._frac_to_dec(Fraction(4.0), cert._CTX_UP)
    for i in range(40):
        pi = Decimal.from_float(float(p[i]))
        qi = Decimal.from_float(float(q[i]))
        exact_min = min(pi, qi)
        if pi > 0 and qi > 0:
            _, lp = cert._dec_ln_interval(pi)
            _, lq = cert._dec_ln_interval(qi)
            ind_hi, _ = cert._dec_exp_interval(lp / s_d + lq / r_d)
            exact_min = min(exact_min, ind_hi)
        for lx, ly in tests:
            lxd, lyd = Decimal.from_float(lx), Decimal.from_float(ly)
            ex, _ = cert._dec_expm1_interval(s_d * lxd)
            ey, _ = cert._dec_expm1_interval(r_d * lyd)
            dx, _ = cert._dec_expm1_interval(lxd)
            dy, _ = cert._dec_expm1_interval(lyd)
            lp1, _ = cert._dec_ln_interval(Decimal(1) + pi * ex)
            lq1, _ = cert._dec_ln_interval(Decimal(1) + qi * ey)
            norm, _ = cert._dec_exp_interval(lp1 / s_d + lq1 / r_d)
            val = (norm - Decimal(1) - pi * dx - qi * dy) / (dx * dy)
            exact_min = min(exact_min, val)
        assert Decimal.from_float(float(rig[i])) >= exact_min


def test_outward_rounded_transcendentals_sound_against_high_precision() -> None:
    """exp_up and log1p_up never underestimate true values across adversarial regimes."""
    from decimal import Decimal

    xs = np.concatenate([
        np.linspace(-30.0, 30.0, 200),
        np.array([-709.0, -708.0, -707.5, -1e-12, -1e-6, 0.0, 1e-12, 1e-6, 0.34657359, 0.3465736, 700.0, 701.0]),
    ])
    eu = cert.exp_up(xs)
    for x, y_up in zip(xs, eu):
        if x > 700.0:
            assert math.isinf(y_up) and y_up > 0
            continue
        xd = Decimal.from_float(float(x))
        _, exact_hi = cert._dec_exp_interval(xd)
        assert Decimal.from_float(float(y_up)) >= exact_hi
        if -600.0 <= x <= 600.0:
            assert float(exact_hi) > 0
            assert (float(y_up) - float(exact_hi)) / float(exact_hi) < 1e-11

    us = np.concatenate([
        np.array([-1.0 + 1e-12, -0.99999, -0.5, -0.125001, -0.125, -0.124999, -1e-9, -1e-15,
                  0.0, 1e-15, 1e-9, 0.124999, 0.125, 0.125001, 0.5, 1.0, 10.0, 1e8]),
        np.linspace(-0.95, 5.0, 150),
    ])
    lu = cert.log1p_up(us)
    for u, y_up in zip(us, lu):
        ud = Decimal.from_float(float(u))
        _, exact_hi = cert._dec_ln_interval(Decimal(1) + ud)
        assert Decimal.from_float(float(y_up)) >= exact_hi
        assert float(y_up) - float(exact_hi) < 1e-11


def test_h_lower_and_theta_tail_exact() -> None:
    """Origin box h_lo and theta tail check are rigorously verified."""
    from fractions import Fraction

    h_lo = cert.compute_h_lower_rigorous(1.25, 2.0, 0.4, 0.3)
    assert 0.0 < h_lo < 1.0
    # Verify p^(1/s) q^(1/r) <= lu*p + lq*q on grid in [0, h_lo]^2
    g = np.linspace(0.0, h_lo, 50)
    pp, qq = np.meshgrid(g, g)
    assert np.all(pp ** (1.0 / 1.25) * qq ** 0.5 <= 0.4 * pp + 0.3 * qq + 1e-15)
    inst_q = cert.jaccard_exact(Fraction(5, 10), Fraction(1, 10))
    assert cert.verify_theta_tail_exact(inst_q, Fraction(220, 1000), Fraction(10**9 - 1, 10**9))
    assert not cert.verify_theta_tail_exact(inst_q, Fraction(1, 10**12), Fraction(10**9 - 1, 10**9))


def test_ov_floor_and_end_points() -> None:
    """Closed forms for approximate OV with equal weights."""
    c = 1.5
    inst = approx_ov.ov_instance(0.2, 0.2, c)
    rho_a, rho_b = approx_ov.two_sided_floor(*inst)
    assert abs(rho_b - (c - 1.0)) < 1e-12 and rho_a < rho_b
    lin, fast = approx_ov.ov_end_points(0.2, 0.2, c)
    assert abs(lin - math.log(1 / (c - 1)) / math.log(c / (c - 1))) < 1e-12
    assert lin < 1.0 - (c - 1.0) ** 2          # better than the Gaussian end point
    assert lin < approx_ov.hm_implicit(c)       # and than the function-inversion bound
    # the end point is tight for the two-class adversary: dual = primal = required value
    dual, primal = approx_ov.end_point_duality(0.2, 0.2, c, 1.0)
    assert abs(dual - 1.0) < 1e-6 and abs(primal - 1.0) < 1e-6
    dual, _ = approx_ov.end_point_duality(0.2, 0.2, c, 0.9)
    assert dual < 1.0


def test_ov_is_trivial_past_the_weight_threshold() -> None:
    """No valid mixture once c >= (w_p + v)^2 / (w_p^2 + v^2)."""
    w_p, v = 0.1, 0.2
    threshold = (w_p + v) ** 2 / (w_p ** 2 + v ** 2)
    _, rho_b = approx_ov.two_sided_floor(*approx_ov.ov_instance(w_p, v, threshold - 0.01))
    assert rho_b < 1.0
    _, rho_b = approx_ov.two_sided_floor(*approx_ov.ov_instance(w_p, v, threshold + 0.01))
    assert rho_b > 1.0


def test_sdpi_closed_form_of_disjointness_laws():
    """sup_x d(y(x) || q) / d(x || p) equals log(1 - q) / log(p), and it is tau* for the OV atom."""
    def kl(x, a):
        x = np.clip(x, 1e-300, 1 - 1e-17)
        return x * np.log(x / a) + (1 - x) * np.log((1 - x) / (1 - a))

    rng = np.random.default_rng(3)
    x = np.concatenate([np.linspace(1e-9, 1 - 1e-9, 4001), 1 - np.geomspace(1e-15, 1e-3, 200)])
    for p, q in [(1 / 3, 1 / 3), (0.1, 0.6), (0.6, 0.1)] + [tuple(v) for v in rng.dirichlet([1, 1, 1], 200)[:, :2]]:
        s_star = approx_ov.sdpi_closed_form(p, q)
        keep = np.abs(x - p) > 1e-3 * min(p, 1 - p)
        ratio = kl((1 - x[keep]) * q / (1 - p), q) / kl(x[keep], p)
        assert ratio.max() <= s_star * (1 + 1e-7) + 1e-12
        assert ratio.max() >= s_star * (1 - 1e-3)
        assert p * q / ((1 - p) * (1 - q)) <= s_star + 1e-12      # squared correlation
    w_p, v, c = 0.1, 0.3, 1.5
    t = (1 - 1 / c) * (w_p + v) / 2
    lin, fast = approx_ov.ov_end_points(w_p, v, c)
    assert abs((1 - approx_ov.sdpi_closed_form(t / v, t / w_p)) - lin) < 1e-12
    assert abs((1 / approx_ov.sdpi_closed_form(t / w_p, t / v) - 1) - fast) < 1e-12


def test_negative_two_state_kernels_are_hypercontractive_at_the_balanced_pair():
    """||K f||_{1 + 1/rho} <= ||f||_{1 + rho} for kernels with second eigenvalue -rho."""
    rng = np.random.default_rng(11)
    log_t = np.concatenate([np.linspace(-30, 30, 4001), [-700.0, 700.0]])
    for trial in range(400):
        rho = rng.uniform(0.01, 0.99)
        a1 = 0.0 if trial % 4 == 0 else rng.uniform(0.0, 1.0 - rho)
        assert approx_ov.negative_kernel_gap(a1, rho, log_t).max() < 1e-12


def test_min_ip_atom_has_the_floor_correlation_and_the_gaussian_value():
    w, s1, s2 = 0.2, 0.02, 0.08
    rho, balanced, (p, q, z) = approx_ov.min_ip(w, s1, s2)
    corr = (z - p * q) / math.sqrt(p * (1 - p) * q * (1 - q))
    assert abs(corr - rho) < 1e-12
    assert abs(rho - ((w - s1) / (w - s2) - 1)) < 1e-12
    theta = 1 / (1 + rho)
    assert abs(cond.v_ind(p, q, z, theta) - balanced) < 2e-4      # the atom is Gaussian-tight there


def test_subset_end_points_match_closed_forms_and_supermajorities():
    import compute_gapss_frontier as frontier

    wq, wu, w2 = 0.1, 0.2, 0.05
    lin, fast = approx_ov.subset_end_points(wq, wu, w2)
    assert abs(lin - math.log(9 / 8) / math.log(6 / 5)) < 1e-12
    assert abs(fast - 1.0) < 1e-12
    wq, wu, w2 = 0.3, 0.4, 0.2
    lin, fast = approx_ov.subset_end_points(wq, wu, w2)
    assert abs(lin - math.log((1 - wq) / (1 - wu)) / math.log((1 - wq) / (1 - wu - wq + w2))) < 1e-12
    assert abs(fast - math.log(wu / wq) / math.log(wq / w2)) < 1e-12
    eps = 1e-3
    assert abs(frontier.di_worker((wq, wu, wq, w2, eps))[1] / eps - lin) < 2e-3
    assert abs(frontier.di_worker((wq, wu, wq, w2, 1 - eps))[1] / eps - fast) < 2e-3


def test_asymmetric_bregman_kl_cube_exact_balanced() -> None:
    """Verify Proposition prop:bregman-kl-cube in both regimes (interior and boundary)."""
    log_t = np.linspace(-25.0, 25.0, 2001)
    for M in (10.0, 100.0, 1000.0):
        c10 = M * math.log(M) - M + 1.0
        c01 = M - 1.0 - math.log(M)
        gamma = c10 / c01
        c_thresh = 2.0 * gamma / (gamma - 1.0)
        for c in (1.5, 2.0, 3.0, 5.0):
            if c <= c_thresh:
                kappa = (1.0 - 1.0 / c) * 2.0 * math.sqrt(gamma) / (gamma + 1.0)
                p = 1.0 / (1.0 + math.sqrt(gamma))
                q = 1.0 - p
                z = p * q + kappa * p * (1.0 - p)
                r_max = 2.0 * c10 / (c * (1.0 + math.sqrt(gamma)) ** 2)
            else:
                kappa = math.sqrt((c - 1.0) / (c + gamma))
                a = kappa / (1.0 + kappa)
                p, q, z = a, 1.0 - a, a
                r_max = c01 * (1.0 - kappa) / (1.0 + kappa)
            # Check valid probability entries of P_0
            p11, p10, p01, p00 = z, p - z, q - z, 1.0 - p - q + z
            assert min(p11, p10, p01, p00) >= -1e-15
            assert abs((p11 + p10 + p01 + p00) - 1.0) < 1e-14
            # Check exact close/far costs D(P_0) = r_max and D(P_0^otimes) = c * r_max
            d_close = c10 * p10 + c01 * p01
            d_far = c10 * p * (1.0 - q) + c01 * q * (1.0 - p)
            assert abs(d_close - r_max) < 1e-12 * max(1.0, r_max)
            assert abs(d_far - c * r_max) < 1e-12 * max(1.0, c * r_max)
            # Check complemented atom satisfies lem:negative-two-point and exact balanced exponent
            a1 = p10 / p
            assert approx_ov.negative_kernel_gap(a1, kappa, log_t).max() < 1e-12
            rho_bal = (1.0 - kappa) / (1.0 + kappa)
            theta_star = 1.0 / (1.0 + kappa)
            assert abs(cond.v_ind(p, q, z, theta_star) - rho_bal) < 2e-4


def _two_point_hc_phi_max(p: float, q: float, kappa: float, r: float, s: float, log_t: np.ndarray) -> float:
    """Maximum of Phi(t) = (1/r') log E_Q[(T f)^r'] - (1/s) log E_U[f^s] over t = exp(log_t)."""
    rp = r / (r - 1.0)
    z = p * q + kappa * math.sqrt(p * (1.0 - p) * q * (1.0 - q))
    c0 = (p - z) / (1.0 - q)
    c1 = z / q
    # Numerically stable log-domain evaluation for t = exp(x)
    # log(1 - c + c e^x): use logaddexp(log(1-c), log(c) + x) when 0 < c < 1
    def _log_lin(c: float, x: np.ndarray) -> np.ndarray:
        if c <= 0.0:
            return np.zeros_like(x)
        if c >= 1.0:
            return x
        return np.logaddexp(math.log(1.0 - c), math.log(c) + x)

    log_x0 = _log_lin(c0, log_t)
    log_x1 = _log_lin(c1, log_t)
    lhs = np.logaddexp(math.log(q) + rp * log_x1, math.log(1.0 - q) + rp * log_x0) / rp
    rhs = np.logaddexp(math.log(1.0 - p), math.log(p) + s * log_t) / s
    return float((lhs - rhs).max())


def test_two_point_hc_general_under_skewness_balance() -> None:
    """Verify Lemma lem:two-point-hc-general across all (r, s) regimes and boundaries."""
    rng = np.random.default_rng(20261229)
    log_t = np.linspace(-25.0, 25.0, 1001)

    # 1. Explicit boundary atoms: c0 = 0 (p = 1 - 1/r, q = 1/s) and c1 = 1 (p = 1/r, q = 1 - 1/s)
    for r in (1.15, 1.5, 2.0, 3.0, 6.0):
        for kappa in (0.15, 0.5, 0.85):
            s = 1.0 + kappa * kappa / (r - 1.0)
            for p, q in ((1.0 - 1.0 / r, 1.0 / s), (1.0 / r, 1.0 - 1.0 / s)):
                gu = (1.0 - 2.0 * p) / math.sqrt(p * (1.0 - p))
                gq = (1.0 - 2.0 * q) / math.sqrt(q * (1.0 - q))
                skew = (s - 2.0) * math.sqrt(r - 1.0) * gu + (r - 2.0) * math.sqrt(s - 1.0) * gq
                assert abs(skew) < 1e-12
                assert _two_point_hc_phi_max(p, q, kappa, r, s, log_t) < 1e-12

    # 2. Random laws across all regimes: s >= 2, r = 2, 1 < r < 2, and (1 < s < 2, r > 2)
    tested = 0
    for r_mode in ("r_lt_2", "r_eq_2", "r_gt_2_s_lt_2", "s_ge_2"):
        mode_tested = 0
        while mode_tested < 40:
            if r_mode == "r_eq_2":
                r = 2.0
                kappa = float(rng.uniform(0.05, 0.95))
                s = 1.0 + kappa * kappa / (r - 1.0)
                p = 0.5
                q = float(rng.uniform(0.05, 0.95))
            elif r_mode == "r_lt_2":
                r = float(rng.uniform(1.05, 1.95))
                kappa = float(rng.uniform(0.05, min(0.95, math.sqrt((r - 1.0) * 0.95))))
                s = 1.0 + kappa * kappa / (r - 1.0)
                p = float(rng.uniform(0.05, 0.95))
                gu = (1.0 - 2.0 * p) / math.sqrt(p * (1.0 - p))
                gq = -(s - 2.0) * math.sqrt(r - 1.0) * gu / ((r - 2.0) * math.sqrt(s - 1.0))
                a = 0.5 * (gq + math.sqrt(gq * gq + 4.0))
                q = 1.0 / (1.0 + a * a)
            elif r_mode == "r_gt_2_s_lt_2":
                r = float(rng.uniform(2.1, 8.0))
                kappa = float(rng.uniform(0.05, 0.95))
                s = 1.0 + kappa * kappa / (r - 1.0)
                if s >= 2.0:
                    continue
                # Pick b in [1/sqrt(r-1), 1] so c1 <= 1 holds
                b_lo = 1.0 / math.sqrt(r - 1.0)
                b = float(rng.uniform(b_lo + 1e-6, 1.0))
                p = (b * b) / (1.0 + b * b)
                gu = 1.0 / b - b
                gq = (2.0 - s) * math.sqrt(r - 1.0) * gu / ((r - 2.0) * math.sqrt(s - 1.0))
                a = 0.5 * (gq + math.sqrt(gq * gq + 4.0))
                q = 1.0 / (1.0 + a * a)
            else:
                r = float(rng.uniform(1.05, 1.8))
                s = float(rng.uniform(2.05, 5.0))
                kappa_sq = (r - 1.0) * (s - 1.0)
                if kappa_sq >= 0.98:
                    continue
                kappa = math.sqrt(kappa_sq)
                p = float(rng.uniform(0.1, 0.9))
                gu = (1.0 - 2.0 * p) / math.sqrt(p * (1.0 - p))
                gq = -(s - 2.0) * math.sqrt(r - 1.0) * gu / ((r - 2.0) * math.sqrt(s - 1.0))
                a = 0.5 * (gq + math.sqrt(gq * gq + 4.0))
                q = 1.0 / (1.0 + a * a)
            z = p * q + kappa * math.sqrt(p * (1.0 - p) * q * (1.0 - q))
            if min(z, p - z, q - z, 1.0 - p - q + z) < -1e-12:
                continue
            assert _two_point_hc_phi_max(p, q, kappa, r, s, log_t) < 1e-12
            mode_tested += 1
            tested += 1
    assert tested == 160


def test_asymmetric_bregman_kl_cube_full_curve() -> None:
    """Verify full-curve exactness of Proposition prop:bregman-kl-cube (parts ii and iii)."""
    log_t = np.linspace(-25.0, 25.0, 1001)
    thetas_grid = (0.05, 0.15, 0.3, 0.5, 0.7, 0.85, 0.95)

    # Test Hamming (gamma = 1) plus KL cubes at M = 10, 100, 1000
    configs = [(1.0, 1.0)]
    for M in (10.0, 100.0, 1000.0):
        c10 = M * math.log(M) - M + 1.0
        c01 = M - 1.0 - math.log(M)
        configs.append((c10, c01))

    for c10, c01 in configs:
        gamma = c10 / c01
        c_thresh = math.inf if gamma == 1.0 else 2.0 * gamma / (gamma - 1.0)
        c_values = [1.5, 2.0, 3.0, 5.0]
        if math.isfinite(c_thresh):
            c_values.append(c_thresh)  # exact transition c = 2*gamma/(gamma - 1)

        for c in c_values:
            if c < c_thresh:
                kappa = (1.0 - 1.0 / c) * 2.0 * math.sqrt(gamma) / (gamma + 1.0)
                u_max = (1.0 - kappa / math.sqrt(gamma)) / (1.0 - kappa * math.sqrt(gamma))
                u_min = (1.0 / math.sqrt(gamma) - kappa) / (math.sqrt(gamma) - kappa)
                assert abs(gamma * u_min * u_max - 1.0) < 1e-12
                r_unif_a = 2.0 * c10 * u_max / (c * (1.0 + u_max) * (1.0 + gamma * u_max))
                r_unif_b = (
                    c10
                    * (2.0 + c * (gamma - 1.0))
                    * (2.0 * gamma - c * (gamma - 1.0))
                    / (c * (gamma + 1.0) * (c * (gamma - 1.0) ** 2 + 4.0 * gamma))
                )
                assert abs(r_unif_a - r_unif_b) < 1e-12 * max(1.0, r_unif_a)
                r_bal = 2.0 * c10 / (c * (1.0 + math.sqrt(gamma)) ** 2)
                if gamma == 1.0:
                    assert abs(r_unif_a - c10 / (2.0 * c)) < 1e-12
            else:
                kappa = math.sqrt((c - 1.0) / (c + gamma))
                r_unif_a = 0.0
                r_bal = c01 * (1.0 - kappa) / (1.0 + kappa)

            theta_star = 1.0 / (1.0 + kappa)
            for theta in (*thetas_grid, theta_star):
                r0 = 1.0 / theta
                s0 = 1.0 + kappa * kappa / (r0 - 1.0)
                v_gauss = theta * (1.0 - theta) * (1.0 - kappa * kappa) / (1.0 - theta + kappa * kappa * theta)
                if c < c_thresh:
                    tau = kappa * theta / (1.0 - theta)
                    u = (
                        (1.0 - kappa / math.sqrt(gamma)) + (1.0 / math.sqrt(gamma) - kappa) * tau
                    ) / (
                        (1.0 - kappa * math.sqrt(gamma)) + (math.sqrt(gamma) - kappa) * tau
                    )
                    assert u_min - 1e-12 <= u <= u_max + 1e-12
                    p = u / (1.0 + u)
                    q = gamma * u / (1.0 + gamma * u)
                    z = p * q + kappa * math.sqrt(p * (1.0 - p) * q * (1.0 - q))
                else:
                    p = 1.0 - theta
                    q = 1.0 / s0
                    z = p
                    assert abs(q - p - v_gauss) < 1e-12
                    corr = math.sqrt(p * (1.0 - q) / (q * (1.0 - p)))
                    assert abs(corr - kappa) < 1e-12

                p11, p10, p01, p00 = z, p - z, q - z, 1.0 - p - q + z
                assert min(p11, p10, p01, p00) >= -1e-14
                assert abs((p11 + p10 + p01 + p00) - 1.0) < 1e-14

                d_close = c10 * p10 + c01 * p01
                d_far = c10 * p * (1.0 - q) + c01 * q * (1.0 - p)
                assert abs(d_far - c * d_close) < 1e-11 * max(1.0, d_far)
                if c < c_thresh:
                    assert d_close >= r_unif_a - 1e-12 * max(1.0, r_unif_a)
                    if abs(theta - theta_star) < 1e-12:
                        assert abs(d_close - r_bal) < 1e-12 * max(1.0, r_bal)
                else:
                    r_th = c01 * (gamma + 1.0) * theta * (1.0 - theta) / (c + gamma - (gamma + 1.0) * theta)
                    assert abs(d_close - c01 * v_gauss) < 1e-12 * max(1.0, d_close)
                    assert abs(d_close - r_th) < 1e-12 * max(1.0, d_close)

                assert _two_point_hc_phi_max(p, q, kappa, r0, s0, log_t) < 1e-12
                # Cross-check against entropic solver on representative interior slopes
                if theta in (0.3, 0.5, 0.7, theta_star):
                    assert abs(cond.v_ind(p, q, z, theta) - v_gauss) < 3e-4


def test_full_regime_hamming_corollary() -> None:
    """Verify Corollary cor:hamming-dd across cr <= 1/2, 1/2 < cr < 1, and (2c-1)r >= 1."""
    for c, r in ((2.0, 0.15), (2.0, 0.30), (1.5, 0.45), (3.0, 0.18)):
        assert 0.0 < r < c * r < 1.0
        if c * r <= 0.5:
            kappa = 1.0 - 1.0 / c
            w_pt, w_bsc = 1.0 - 2.0 * c * r, 2.0 * c * r
            close_m = w_bsc * (1.0 - kappa) / 2.0
            far_m = w_bsc * 0.5
            rho_bal = 1.0 / (2.0 * c - 1.0)
        else:
            assert (2.0 * c - 1.0) * r < 1.0
            kappa = (c - 1.0) * r / (1.0 - c * r)
            w_pt, w_bsc = 2.0 * c * r - 1.0, 2.0 * (1.0 - c * r)
            close_m = w_pt * 1.0 + w_bsc * (1.0 - kappa) / 2.0
            far_m = w_pt * 1.0 + w_bsc * 0.5
            rho_bal = (1.0 - (2.0 * c - 1.0) * r) / (1.0 - r)
            assert rho_bal < 1.0 / (2.0 * c - 1.0)
        assert w_pt >= 0.0 and w_bsc > 0.0 and abs(w_pt + w_bsc - 1.0) < 1e-14
        assert abs(close_m - r) < 1e-13
        assert abs(far_m - c * r) < 1e-13
        assert abs((1.0 - kappa) / (1.0 + kappa) - rho_bal) < 1e-13
        # Verify BSC atom matches Gaussian support function at multiple slopes
        p_bsc, q_bsc, z_bsc = 0.5, 0.5, 0.25 * (1.0 + kappa)
        for theta in (0.25, 0.5, 1.0 / (1.0 + kappa), 0.75):
            v_g = theta * (1.0 - theta) * (1.0 - kappa * kappa) / (1.0 - theta + kappa * kappa * theta)
            assert abs(cond.v_ind(p_bsc, q_bsc, z_bsc, theta) - v_g) < 3e-4


def test_wildcards_full_range_sdpi_and_holder() -> None:
    """Verify Proposition prop:wildcards across all delta in (0, 1) and beta in [1/8, 1/4]."""
    # 1. Part (i): reverse-BEC SDPI s*(U; Q) = max(1 - delta, log(2)/log(2/(1 - delta)))
    ts = np.linspace(1e-4, 1.0 - 1e-9, 400)
    for delta in (0.1, 0.3, 0.5, 0.65, 0.75, 0.9):
        c_star = max(1.0 - delta, math.log(2.0) / math.log(2.0 / (1.0 - delta)))
        k = (1.0 - delta) / delta
        # Check exact envelope function m(t) >= 0 on (0, 1)
        s_grid = np.linspace(1.0 - delta + 1e-7, 1.0 - 1e-9, 500)
        t_grid = np.sqrt(np.maximum(0.0, s_grid * s_grid - (k * (1.0 - s_grid)) ** 2))
        u = np.clip(t_grid / s_grid, 0.0, 1.0 - 1e-15)
        h_u = 0.5 * (1.0 + u) * np.log(1.0 + u) + 0.5 * (1.0 - u) * np.log(1.0 - u)
        h_t = 0.5 * (1.0 + t_grid) * np.log(1.0 + t_grid) + 0.5 * (1.0 - t_grid) * np.log(1.0 - t_grid)
        d_s = s_grid * np.log(s_grid / (1.0 - delta)) + (1.0 - s_grid) * np.log((1.0 - s_grid) / delta)
        m_vals = c_star * (d_s + s_grid * h_u) - h_t
        assert float(m_vals.min()) >= -1e-12
        # Verify envelope derivative formula m''(t) sign matches proof
        A_s = s_grid + k * k * (1.0 - s_grid)
        num = c_star - (1.0 - c_star) * A_s
        if delta <= 0.5:
            assert float(num.min()) >= -1e-12
        else:
            assert num[0] > 0.0 and num[-1] < 0.0

    # 2. Part (ii): Holder inequality q0^p q1 + q1^p q0 <= 2^{-p} for all p in [2, 3]
    xs = np.linspace(0.0, 1.0, 2001)
    for beta in (0.125, 0.15, 0.2, 0.25):
        p = math.log2(1.0 / beta)
        assert 2.0 - 1e-12 <= p <= 3.0 + 1e-12
        vals = (xs ** p) * (1.0 - xs) + ((1.0 - xs) ** p) * xs
        assert float(vals.max()) <= beta + 1e-12
        # Verify sharp transition: for p > 3, f_p exceeds 2^{-p} near 1/2
    p_above = 3.2
    vals_above = (xs ** p_above) * (1.0 - xs) + ((1.0 - xs) ** p_above) * xs
    assert float(vals_above.max()) > 2.0 ** (-p_above) + 1e-5
