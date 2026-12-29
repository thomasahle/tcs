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
