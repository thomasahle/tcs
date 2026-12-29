"""Rigorous outward-rounded interval certifier for the balanced DNNS exponent of GapSS.

What is certified.  For an exact rational GapSS instance (w_q, w_u, w_1, w_2)
and a target rho, this script proves that (rho, rho) lies in A_DD, i.e., that
for every theta in (0, 1) no valid hidden-label mixture has all atoms
hypercontractive at (1/theta, 1/(1 - theta + rho)).  By Proposition
`prop:dd-halfspace` of `dnns.tex` and Theorem `thm:kl-peeling`, DNNS then has
balanced exponent at most rho.

Coverage of theta in (0, 1) (with zero gaps):
  * (0, rho]:  V_DD(theta) <= theta <= rho holds analytically for every law.
  * [rho, theta_max] with theta_max = 1 - 1e-9:  tiled by exact Fraction
    subintervals [ta, tb] with ta_{i+1} == tb_i.  On each subinterval, pick
    IEEE-754 floats s >= 1/(1 - tb + rho) and r >= 1/ta (verified in exact
    Fraction arithmetic).  Because L_p norms increase with p, hypercontractivity
    at (1/theta, 1/(1 - theta + rho)) implies hypercontractivity at (r, s).
  * [theta_max, 1):  verified in 50-digit outward-rounded Decimal arithmetic
    via the scale-invariant correlation floor
        kappa_1 = (w_1 - w_2) / sqrt((w_u - w_2)(w_q - w_2)),
    which gives V_DD(theta) <= (1 - theta)(1 - kappa_1^2)/kappa_1^2 < rho.

Outward-rounded interval soundness (zero reliance on libm transcendental rounding):
  * All scalar parameters (dual inequality lu*w_u + lq*w_q + mu*w_2 < w_1,
    exponent upper bounds r, s, origin box h_lo, and per-test brackets for
    exp(s*lx)-1, exp(r*ly)-1, exp(lx)-1, exp(ly)-1) are verified in exact
    Fraction or 50-digit Decimal arithmetic using a self-contained Taylor
    series with explicit Lagrange remainder (no libm calls).
  * On every passing leaf cell [p1, p2] x [q1, q2] (with exact dyadic endpoints),
    the upper bound on Zub(p, q) and the lower bound on lu*p1 + lq*q1 + mu*p1*q1
    are computed using strictly outward-rounded IEEE-754 binary64 arithmetic
    (1-ULP nextafter widening on every +, -, *, /, plus self-contained
    range-reduced Taylor polynomials with explicit remainders for exp and log1p).
    A cell is discarded ONLY if it lies inside [0, h_lo]^2 or passes the
    outward-rounded check cell_upper_rigorous <= rhs_lo.
  * Fast standard floating point is used only to propose LP multipliers and to
    pre-filter cells that will be split anyway; it can never pass a cell.

Scaling.  Condition (*) does not involve the instance, and both the dual check
and the theta_max tail check depend only on the ratios w_q : w_u : w_1 : w_2.
A certificate therefore holds for every density at once; for Jaccard thresholds
and equal set sizes it holds for all set sizes.

Usage (from `scripts/`):
    python certify_gapss.py                     # loose targets, fast
    python certify_gapss.py --tight             # the targets of TIGHT
    python certify_gapss.py --jaccard-table     # all 14 Jaccard rows + 2 benchmarks
    python certify_gapss.py 0.001 0.001 0.000666667 0.000181818 0.228
"""

from __future__ import annotations

import decimal
from decimal import Decimal
from fractions import Fraction
import functools
import math
import sys
import time
from typing import List, Optional, Sequence, Tuple, Union

import numpy as np
from scipy.optimize import linprog

import gapss_condensed as C

Num = Union[float, int, Fraction]
Instance = Tuple[float, float, float, float]
ExactInstance = Tuple[Fraction, Fraction, Fraction, Fraction]
LOG_X = np.linspace(-18.0, 18.0, 3601)

# ---------------------------------------------------------------------------
# High-precision Decimal outward-rounded scalar helpers (zero libm dependence)
# ---------------------------------------------------------------------------

_DEC_PREC = 60
_CTX_UP = decimal.Context(prec=_DEC_PREC, rounding=decimal.ROUND_CEILING)
_CTX_DN = decimal.Context(prec=_DEC_PREC, rounding=decimal.ROUND_FLOOR)


def _frac_to_dec(q: Fraction, ctx: decimal.Context) -> Decimal:
    return ctx.divide(Decimal(q.numerator), Decimal(q.denominator))


def _dec_to_float_up(d: Decimal) -> float:
    """Return a float64 f guaranteed to satisfy Fraction(f) >= d (for finite d)."""
    if d.is_infinite():
        return math.inf if d > 0 else -math.inf
    f = float(d)
    if math.isnan(f):
        return math.inf
    if math.isinf(f):
        return f
    q_d = Fraction(d)
    while Fraction(f) < q_d:
        f = math.nextafter(f, math.inf)
    return f


def _dec_to_float_dn(d: Decimal) -> float:
    """Return a float64 f guaranteed to satisfy Fraction(f) <= d (for finite d)."""
    if d.is_infinite():
        return math.inf if d > 0 else -math.inf
    f = float(d)
    if math.isnan(f):
        return -math.inf
    if math.isinf(f):
        return f
    q_d = Fraction(d)
    while Fraction(f) > q_d:
        f = math.nextafter(f, -math.inf)
    return f


def _dec_exp_interval(x: Decimal) -> Tuple[Decimal, Decimal]:
    """Rigorous [lo, hi] bracket for exp(x) using halving + Taylor series + Lagrange remainder.

    Uses only Decimal +, -, *, / with explicit ROUND_FLOOR / ROUND_CEILING.
    """
    if x == 0:
        return Decimal(1), Decimal(1)
    # Handle negative x via exp(x) = 1 / exp(-x) so every Taylor term is positive.
    if x < 0:
        lo_pos, hi_pos = _dec_exp_interval(-x)
        lo = _CTX_DN.divide(Decimal(1), hi_pos)
        hi = _CTX_UP.divide(Decimal(1), lo_pos)
        return lo, hi
    # Now x > 0. Halve k times until y = x / 2^k <= 1/4.
    k = 0
    y_dn = x
    y_up = x
    two = Decimal(2)
    quarter = Decimal("0.25")
    while y_up > quarter:
        y_dn = _CTX_DN.divide(y_dn, two)
        y_up = _CTX_UP.divide(y_up, two)
        k += 1
    # Taylor series up to degree N = 45: on [0, 1/4], exp(y) < 2, remainder <= 2 * y^46 / 46! < 1e-85.
    N = 45
    sum_dn = Decimal(1)
    sum_up = Decimal(1)
    term_dn = Decimal(1)
    term_up = Decimal(1)
    for j in range(1, N + 1):
        dj = Decimal(j)
        term_dn = _CTX_DN.divide(_CTX_DN.multiply(term_dn, y_dn), dj)
        term_up = _CTX_UP.divide(_CTX_UP.multiply(term_up, y_up), dj)
        sum_dn = _CTX_DN.add(sum_dn, term_dn)
        sum_up = _CTX_UP.add(sum_up, term_up)
    # Add explicit Lagrange remainder bound: exp(y) <= 2 on [0, 1/4], so rem <= 2 * term_up * y_up / (N+1).
    rem_up = _CTX_UP.divide(_CTX_UP.multiply(_CTX_UP.multiply(two, term_up), y_up), Decimal(N + 1))
    sum_up = _CTX_UP.add(sum_up, rem_up)
    # Square k times with outward rounding.
    for _ in range(k):
        sum_dn = _CTX_DN.multiply(sum_dn, sum_dn)
        sum_up = _CTX_UP.multiply(sum_up, sum_up)
    return sum_dn, sum_up


def _dec_expm1_interval(x: Decimal) -> Tuple[Decimal, Decimal]:
    """Rigorous [lo, hi] bracket for exp(x) - 1 (accurate even near x = 0)."""
    if x == 0:
        return Decimal(0), Decimal(0)
    if abs(x) <= Decimal("0.25"):
        # Direct Taylor series without cancellation at 1.
        N = 45
        if x > 0:
            sum_dn = Decimal(0)
            sum_up = Decimal(0)
            term_dn = Decimal(1)
            term_up = Decimal(1)
            for j in range(1, N + 1):
                dj = Decimal(j)
                term_dn = _CTX_DN.divide(_CTX_DN.multiply(term_dn, x), dj)
                term_up = _CTX_UP.divide(_CTX_UP.multiply(term_up, x), dj)
                sum_dn = _CTX_DN.add(sum_dn, term_dn)
                sum_up = _CTX_UP.add(sum_up, term_up)
            rem_up = _CTX_UP.divide(_CTX_UP.multiply(_CTX_UP.multiply(Decimal(2), term_up), x), Decimal(N + 1))
            return sum_dn, _CTX_UP.add(sum_up, rem_up)
        else:
            # exp(-v) - 1 = -(exp(v) - 1) / exp(v)
            v = -x
            em1_dn, em1_up = _dec_expm1_interval(v)
            e_dn, e_up = _dec_exp_interval(v)
            lo = -_CTX_UP.divide(em1_up, e_dn)
            hi = -_CTX_DN.divide(em1_dn, e_up)
            return lo, hi
    e_dn, e_up = _dec_exp_interval(x)
    return _CTX_DN.subtract(e_dn, Decimal(1)), _CTX_UP.subtract(e_up, Decimal(1))


def _dec_ln_interval(x: Decimal) -> Tuple[Decimal, Decimal]:
    """Rigorous [lo, hi] bracket for ln(x) for x > 0, using only Decimal +, -, *, /."""
    if x <= 0:
        raise ValueError("ln requires x > 0")
    if x == 1:
        return Decimal(0), Decimal(0)
    # Reduce x = m * 2^k with m in [0.75, 1.5] using exact multiplication/division by 2.
    # For ln(2), compute via atanh(1/3): ln(2) = 2 * sum_{j>=0} (1/3)^(2j+1) / (2j+1).
    two = Decimal(2)
    m_dn = x
    m_up = x
    k = 0
    while m_up > Decimal("1.5"):
        m_dn = _CTX_DN.divide(m_dn, two)
        m_up = _CTX_UP.divide(m_up, two)
        k += 1
    while m_dn < Decimal("0.75"):
        m_dn = _CTX_DN.multiply(m_dn, two)
        m_up = _CTX_UP.multiply(m_up, two)
        k -= 1

    def _ln_near_one(z: Decimal) -> Tuple[Decimal, Decimal]:
        # ln(z) = 2 * sum_{j>=0} t^(2j+1) / (2j+1) with t = (z - 1) / (z + 1), |t| <= 1/5.
        if z == 1:
            return Decimal(0), Decimal(0)
        if z < 1:
            # ln(z) = -ln(1/z) with 1/z > 1
            inv_dn = _CTX_DN.divide(Decimal(1), z)
            inv_up = _CTX_UP.divide(Decimal(1), z)
            l_dn, _ = _ln_near_one(inv_dn)
            _, l_up = _ln_near_one(inv_up)
            return -l_up, -l_dn
        # z > 1, so t = (z - 1) / (z + 1) in (0, 1/5]. All terms positive!
        t_dn = _CTX_DN.divide(_CTX_DN.subtract(z, Decimal(1)), _CTX_UP.add(z, Decimal(1)))
        t_up = _CTX_UP.divide(_CTX_UP.subtract(z, Decimal(1)), _CTX_DN.add(z, Decimal(1)))
        t2_dn = _CTX_DN.multiply(t_dn, t_dn)
        t2_up = _CTX_UP.multiply(t_up, t_up)
        p_dn, p_up = t_dn, t_up
        s_dn, s_up = Decimal(0), Decimal(0)
        M = 40  # t^81 <= (1/5)^81 < 1e-56
        for j in range(M):
            denom = Decimal(2 * j + 1)
            s_dn = _CTX_DN.add(s_dn, _CTX_DN.divide(p_dn, denom))
            s_up = _CTX_UP.add(s_up, _CTX_UP.divide(p_up, denom))
            p_dn = _CTX_DN.multiply(p_dn, t2_dn)
            p_up = _CTX_UP.multiply(p_up, t2_up)
        # Tail <= p_up / ((2M+1) * (1 - t2_up))
        one_m_t2_dn = _CTX_DN.subtract(Decimal(1), t2_up)
        tail_up = _CTX_UP.divide(p_up, _CTX_DN.multiply(Decimal(2 * M + 1), one_m_t2_dn))
        s_up = _CTX_UP.add(s_up, tail_up)
        return _CTX_DN.multiply(two, s_dn), _CTX_UP.multiply(two, s_up)

    # ln(2) = 2 * atanh(1/3), t = 1/3 <= 1/3 -> 60 terms gives (1/3)^121 < 1e-57
    ln2_dn, ln2_up = _LN2_DEC_INTERVAL
    lm_dn, _ = _ln_near_one(m_dn)
    _, lm_up = _ln_near_one(m_up)
    if k >= 0:
        dk = Decimal(k)
        return (
            _CTX_DN.add(lm_dn, _CTX_DN.multiply(dk, ln2_dn)),
            _CTX_UP.add(lm_up, _CTX_UP.multiply(dk, ln2_up)),
        )
    else:
        dk = Decimal(-k)
        return (
            _CTX_DN.subtract(lm_dn, _CTX_UP.multiply(dk, ln2_up)),
            _CTX_UP.subtract(lm_up, _CTX_DN.multiply(dk, ln2_dn)),
        )


def _compute_ln2_dec_interval() -> Tuple[Decimal, Decimal]:
    """Rigorous 60-digit bracket for ln(2) = 2 * sum_{j>=0} (1/3)^(2j+1) / (2j+1)."""
    one = Decimal(1)
    three = Decimal(3)
    nine = Decimal(9)
    t_dn = _CTX_DN.divide(one, three)
    t_up = _CTX_UP.divide(one, three)
    t2_dn = _CTX_DN.divide(one, nine)
    t2_up = _CTX_UP.divide(one, nine)
    p_dn, p_up = t_dn, t_up
    s_dn, s_up = Decimal(0), Decimal(0)
    M = 65  # (1/3)^131 < 1e-62
    for j in range(M):
        denom = Decimal(2 * j + 1)
        s_dn = _CTX_DN.add(s_dn, _CTX_DN.divide(p_dn, denom))
        s_up = _CTX_UP.add(s_up, _CTX_UP.divide(p_up, denom))
        p_dn = _CTX_DN.multiply(p_dn, t2_dn)
        p_up = _CTX_UP.multiply(p_up, t2_up)
    # 1 - (1/9) = 8/9
    eight_ninths_dn = _CTX_DN.divide(Decimal(8), nine)
    tail_up = _CTX_UP.divide(p_up, _CTX_DN.multiply(Decimal(2 * M + 1), eight_ninths_dn))
    s_up = _CTX_UP.add(s_up, tail_up)
    two = Decimal(2)
    return _CTX_DN.multiply(two, s_dn), _CTX_UP.multiply(two, s_up)


_LN2_DEC_INTERVAL = _compute_ln2_dec_interval()
_LN2_LO = _dec_to_float_dn(_LN2_DEC_INTERVAL[0])
_LN2_HI = _dec_to_float_up(_LN2_DEC_INTERVAL[1])
_INV_LN2 = 1.0 / math.log(2.0)

# Rigorous float64 constants for vectorized exp_up and log1p_up (computed from exact Fractions).
_INV_FACT_HI = [
    _dec_to_float_up(_frac_to_dec(Fraction(1, math.factorial(j)), _CTX_UP))
    for j in range(13)
]
_INV_FACT_LO = [
    _dec_to_float_dn(_frac_to_dec(Fraction(1, math.factorial(j)), _CTX_DN))
    for j in range(13)
]
# On [0, 0.4], exp(0.4) < 1.4919 < 1.5, so Lagrange remainder at degree 12 is <= (3/2) / 12! * u^12.
_EXP_REM12_HI = _dec_to_float_up(_frac_to_dec(Fraction(3, 2 * math.factorial(12)), _CTX_UP))

_INV_J_HI = [0.0] + [
    _dec_to_float_up(_frac_to_dec(Fraction(1, j), _CTX_UP))
    for j in range(1, 16)
]
_INV_J_LO = [0.0] + [
    _dec_to_float_dn(_frac_to_dec(Fraction(1, j), _CTX_DN))
    for j in range(1, 16)
]
# For atanh tail on t in [0, 0.175]: 2 * sum_{j>=7} t^(2j+1)/(2j+1) <= (2 / (15 * (1 - 0.175^2))) * t^15 < 0.14 * t^15.
_ATANH_TAIL15_HI = _dec_to_float_up(
    _frac_to_dec(Fraction(2, 15) / (Fraction(1) - Fraction(175, 1000) ** 2), _CTX_UP)
)


# ---------------------------------------------------------------------------
# Vectorized outward-rounded IEEE-754 binary64 arithmetic (zero libm dependence)
# ---------------------------------------------------------------------------

def _add_up(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    return np.nextafter(np.add(a, b), np.inf)


def _add_dn(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    return np.nextafter(np.add(a, b), -np.inf)


def _sub_up(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    return np.nextafter(np.subtract(a, b), np.inf)


def _sub_dn(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    return np.nextafter(np.subtract(a, b), -np.inf)


def _mul_up(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    return np.nextafter(np.multiply(a, b), np.inf)


def _mul_dn(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    return np.nextafter(np.multiply(a, b), -np.inf)


def _div_up(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    return np.nextafter(np.divide(a, b), np.inf)


def _div_dn(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    return np.nextafter(np.divide(a, b), -np.inf)


def exp_up(x: np.ndarray) -> np.ndarray:
    """Provably sound upper bound on exp(x) using only IEEE-754 +, -, *, /, ldexp."""
    x = np.asarray(x, dtype=np.float64)
    in_range = np.isfinite(x) & (x <= 700.0) & (x >= -708.0)
    xc = np.where(in_range, x, 0.0)

    k = np.rint(xc * _INV_LN2)
    k_int = k.astype(np.int32)
    # Upper bound on r = xc - k * ln(2):
    r_hi = np.where(
        k >= 0.0,
        _sub_up(xc, _mul_dn(k, _LN2_LO)),
        _add_up(xc, _mul_up(-k, _LN2_HI)),
    )

    # Branch 1: r_hi >= 0 -> all Taylor terms positive + Lagrange remainder (exp(0.4) < 1.5).
    u = np.where((r_hi >= 0.0) & (r_hi <= 0.4), r_hi, 0.0)
    poly_pos = _EXP_REM12_HI
    for j in range(11, 0, -1):
        poly_pos = _add_up(_INV_FACT_HI[j], _mul_up(u, poly_pos))
    poly_pos = _add_up(1.0, _mul_up(u, poly_pos))

    # Branch 2: r_hi < 0 -> v = -r_hi > 0, exp(r_hi) = 1 / exp(v) <= 1 / partial_sum_dn(v).
    v = np.where((r_hi < 0.0) & (r_hi >= -0.4), -r_hi, 0.0)
    poly_neg_dn = _INV_FACT_LO[11]
    for j in range(10, 0, -1):
        poly_neg_dn = _add_dn(_INV_FACT_LO[j], _mul_dn(v, poly_neg_dn))
    poly_neg_dn = _add_dn(1.0, _mul_dn(v, poly_neg_dn))
    exp_neg_hi = _div_up(1.0, np.maximum(poly_neg_dn, 1e-300))

    exp_r_hi = np.where(r_hi >= 0.0, poly_pos, exp_neg_hi)
    # ldexp is exact for normal outputs; 1-ULP nextafter also covers subnormal rounding.
    scaled = np.nextafter(np.ldexp(exp_r_hi, k_int), np.inf)
    # Any unexpected out-of-range r_hi returns +inf (sound).
    ok_r = (r_hi <= 0.4) & (r_hi >= -0.4) & np.isfinite(scaled)
    out = np.where(ok_r, scaled, np.inf)
    # Underflow branch: for x < -708, exp(x) < exp(-708) < 2^-1021.
    out = np.where(x < -708.0, np.where(x == -np.inf, 0.0, 2.0 ** -1021), out)
    # Overflow / NaN branch: return +inf.
    out = np.where((x > 700.0) | np.isnan(x), np.inf, out)
    return out


def _log_pos_up(z: np.ndarray) -> np.ndarray:
    """Provably sound upper bound on ln(z) for finite z > 0 (returns -inf at z == 0)."""
    z = np.asarray(z, dtype=np.float64)
    pos = np.isfinite(z) & (z > 0.0)
    zc = np.where(pos, z, 1.0)
    m, k = np.frexp(zc)  # exact in IEEE-754: zc = m * 2^k, m in [0.5, 1)
    # Shift to m in [sqrt(1/2), sqrt(2)] using exact multiplication by 2.
    low = m < 0.7071067811865476
    m = np.where(low, 2.0 * m, m)
    k = np.where(low, k - 1, k)

    # Branch m >= 1: t = (m - 1)/(m + 1) in [0, 0.1716]; all odd atanh terms positive + tail.
    m_ge = np.where(m >= 1.0, m, 1.0)
    t_hi = _div_up(_sub_up(m_ge, 1.0), _add_dn(m_ge, 1.0))
    t2_hi = _mul_up(t_hi, t_hi)
    # Horner for sum_{j=0..6} t^(2j+1)/(2j+1) + (tail15/2)*t^15:
    # We compute 2 * sum + _ATANH_TAIL15_HI * t^15.
    p_hi = t_hi
    s_hi = p_hi  # j = 0: t / 1
    for odd in (3, 5, 7, 9, 11, 13):
        p_hi = _mul_up(p_hi, t2_hi)
        s_hi = _add_up(s_hi, _mul_up(p_hi, _INV_J_HI[odd]))
    p15_hi = _mul_up(p_hi, t2_hi)
    lm_ge_hi = _add_up(2.0 * s_hi, _mul_up(p15_hi, _ATANH_TAIL15_HI))
    lm_ge_hi = np.where(t_hi <= 0.175, lm_ge_hi, np.inf)

    # Branch m < 1: w = (1 - m)/(1 + m) in (0, 0.1716]; ln(m) = -2 * sum >= -2 * partial_dn -> upper bound.
    m_lt = np.where(m < 1.0, m, 1.0)
    w_lo = np.maximum(0.0, _div_dn(_sub_dn(1.0, m_lt), _add_up(1.0, m_lt)))
    w2_lo = np.maximum(0.0, _mul_dn(w_lo, w_lo))
    p_lo = w_lo
    s_lo = p_lo  # j = 0: w / 1
    for odd in (3, 5, 7, 9, 11, 13):
        p_lo = np.maximum(0.0, _mul_dn(p_lo, w2_lo))
        s_lo = np.maximum(0.0, _add_dn(s_lo, np.maximum(0.0, _mul_dn(p_lo, _INV_J_LO[odd]))))
    lm_lt_hi = -(2.0 * s_lo)  # exact negation and multiplication by 2

    lm_hi = np.where(m >= 1.0, lm_ge_hi, lm_lt_hi)
    kf = k.astype(np.float64)
    k_ln2_hi = np.where(k >= 0, _mul_up(kf, _LN2_HI), -_mul_dn(-kf, _LN2_LO))
    res = _add_up(lm_hi, k_ln2_hi)
    res = np.where(z == 0.0, -np.inf, res)
    res = np.where((z < 0.0) | np.isnan(z) | np.isposinf(z), np.inf, res)
    return res


def log1p_up(u: np.ndarray) -> np.ndarray:
    """Provably sound upper bound on ln(1 + u) using only IEEE-754 +, -, *, /, frexp."""
    u = np.asarray(u, dtype=np.float64)

    # Small positive u in [0, 0.125]: alternating series truncated at odd term u^13/13 is an upper bound.
    u_sp = np.where((u >= 0.0) & (u <= 0.125), u, 0.0)
    p_hi = u_sp
    p_lo = u_sp
    pos_hi = u_sp  # j = 1
    neg_lo = np.zeros_like(u_sp)
    for j in range(2, 14):
        p_hi = _mul_up(p_hi, u_sp)
        p_lo = np.maximum(0.0, _mul_dn(p_lo, u_sp))
        if j % 2 == 1:
            pos_hi = _add_up(pos_hi, _mul_up(p_hi, _INV_J_HI[j]))
        else:
            neg_lo = np.maximum(0.0, _add_dn(neg_lo, np.maximum(0.0, _mul_dn(p_lo, _INV_J_LO[j]))))
    res_sp = _sub_up(pos_hi, neg_lo)

    # Small negative u in [-0.125, 0): v = -u, ln(1 - v) = -sum v^j/j <= -partial_sum_dn.
    v_sn = np.where((u < 0.0) & (u >= -0.125), -u, 0.0)
    pv_lo = v_sn
    sv_lo = v_sn  # j = 1
    for j in range(2, 13):
        pv_lo = np.maximum(0.0, _mul_dn(pv_lo, v_sn))
        sv_lo = np.maximum(0.0, _add_dn(sv_lo, np.maximum(0.0, _mul_dn(pv_lo, _INV_J_LO[j]))))
    res_sn = -sv_lo

    # General branch: z_hi = add_up(1, u) >= 1 + u.
    in_gen = (u > 0.125) | ((u < -0.125) & (u > -1.0))
    u_gen = np.where(in_gen, u, 0.0)
    z_hi = _add_up(1.0, u_gen)
    res_gen = _log_pos_up(z_hi)

    out = np.where(
        (u >= 0.0) & (u <= 0.125),
        res_sp,
        np.where((u < 0.0) & (u >= -0.125), res_sn, res_gen),
    )
    out = np.where(u == -1.0, -np.inf, out)
    out = np.where((u < -1.0) | np.isnan(u) | np.isposinf(u), np.inf, out)
    return out


# ---------------------------------------------------------------------------
# Exact instance helpers and test-pair generation
# ---------------------------------------------------------------------------

def to_exact_instance(inst: Sequence[Num]) -> ExactInstance:
    """Convert a 4-tuple (w_q, w_u, w_1, w_2) to exact Fractions."""
    if len(inst) != 4:
        raise ValueError("instance must have 4 elements")
    out = []
    for x in inst:
        if isinstance(x, Fraction):
            out.append(x)
        else:
            out.append(Fraction(x))
    return (out[0], out[1], out[2], out[3])


def jaccard_exact(j1: Fraction, j2: Fraction) -> ExactInstance:
    """Scale-invariant exact rational ratios (1, 1, 2*j1/(1+j1), 2*j2/(1+j2)) for equal-size Jaccard."""
    return (Fraction(1), Fraction(1), 2 * j1 / (1 + j1), 2 * j2 / (1 + j2))


def extremal_test(p: float, q: float, theta: float, rho: float) -> Optional[Tuple[float, float]]:
    """A test pair (log x, log y) nearly tight at the largest hypercontractive overlap."""
    rp, s = 1.0 / (1.0 - theta), 1.0 / (1.0 - theta + rho)
    lo, hi = p * q, min(p, q)
    if hi <= lo * (1 + 1e-9):
        return None
    for _ in range(34):
        mid = 0.5 * (lo + hi)
        if C.hc_holds(p, q, mid, rp, s):
            lo = mid
        else:
            hi = mid
    z = min(hi * (1 + 1e-6), min(p, q))
    c1, c0 = z / q, (p - z) / (1.0 - q)
    if c1 <= c0:
        return None
    with np.errstate(divide="ignore"):
        la0 = np.logaddexp(np.log(1.0 - c0), np.log(c0) + LOG_X)
        la1 = np.logaddexp(np.log(1.0 - c1), np.log(c1) + LOG_X)
    gap = (
        np.logaddexp(math.log1p(-q) + rp * la0, math.log(q) + rp * la1) / rp
        - np.logaddexp(math.log1p(-p), math.log(p) + s * LOG_X) / s
    )
    gap[np.abs(LOG_X) < 0.03] = -np.inf
    k = int(np.argmax(gap))
    lx = float(LOG_X[k])
    ly = (rp - 1.0) * float(la1[k] - la0[k])
    if not np.isfinite(ly) or lx * ly <= 1e-6:
        return None
    return lx, float(np.clip(ly, -60.0, 60.0))


@functools.lru_cache(maxsize=None)
def choose_tests(inst: Instance, theta: float, rho: float) -> List[Tuple[float, float]]:
    """Log test pairs (log x, log y), tight at anchors spread over scales."""
    wq, wu, w1, w2 = inst
    p0, q0 = w2 / wq, w2 / wu
    anchors = []
    for j in range(-22, 5):
        t = 2.0 ** (j / 2.0)
        for k in (1.0, 0.5, 2.0, 0.25, 4.0):
            p, q = t * p0 * math.sqrt(k), t * q0 / math.sqrt(k)
            if 1e-7 < p < 0.999 and 1e-7 < q < 0.999:
                anchors.append((p, q))
    tests = set()
    for p, q in anchors:
        pair = extremal_test(p, q, theta, rho)
        if pair is not None:
            lx, ly = round(pair[0], 2), round(pair[1], 3)
            if lx * ly > 1e-6:
                tests.add((lx, ly))
    return sorted(tests)


class Bounds:
    """Fast heuristic upper bounds AND provably sound outward-rounded interval upper bounds
    for one theta interval with fixed exact float64 exponents (s, r)."""

    def __init__(self, tests: Sequence[Tuple[float, float]], s: float, r: float) -> None:
        self.s = float(s)
        self.r = float(r)
        if not (self.s > 1.0 and self.r > 1.0):
            raise ValueError("need s > 1 and r > 1")

        # Fast arrays (used ONLY for LP proposal and heuristic pre-filtering)
        lx = np.array([t[0] for t in tests], dtype=np.float64)
        ly = np.array([t[1] for t in tests], dtype=np.float64)
        self.up = lx > 0
        self.ex = np.expm1(self.s * lx)
        self.ey = np.expm1(self.r * ly)
        self.dx = np.expm1(lx)
        self.dy = np.expm1(ly)
        if not (np.all(self.dx * self.dy > 0) and np.all((lx > 0) == (ly > 0))):
            raise ValueError("degenerate test pair")

        # Exact Decimal outward-rounded scalar brackets for rigorous verification
        s_frac = Fraction(self.s)
        r_frac = Fraction(self.r)
        self.inv_s_lo = _dec_to_float_dn(_frac_to_dec(Fraction(1) / s_frac, _CTX_DN))
        self.inv_s_hi = _dec_to_float_up(_frac_to_dec(Fraction(1) / s_frac, _CTX_UP))
        self.inv_r_lo = _dec_to_float_dn(_frac_to_dec(Fraction(1) / r_frac, _CTX_DN))
        self.inv_r_hi = _dec_to_float_up(_frac_to_dec(Fraction(1) / r_frac, _CTX_UP))

        n = len(tests)
        self.ex_hi = np.empty(n, dtype=np.float64)
        self.ey_hi = np.empty(n, dtype=np.float64)
        self.dx_lo = np.empty(n, dtype=np.float64)
        self.dy_lo = np.empty(n, dtype=np.float64)
        self.neg_dx_hi = np.empty(n, dtype=np.float64)
        self.neg_dy_hi = np.empty(n, dtype=np.float64)
        self.denom_lo = np.empty(n, dtype=np.float64)
        self.denom_hi = np.empty(n, dtype=np.float64)

        for k, (lx_f, ly_f) in enumerate(tests):
            lx_q = Fraction(float(lx_f))
            ly_q = Fraction(float(ly_f))
            if (lx_q > 0) != (ly_q > 0) or lx_q == 0 or ly_q == 0:
                raise ValueError("degenerate test pair")
            # Bracket exact dyadic float values in 60-digit Decimal.
            lx_dn = _frac_to_dec(lx_q, _CTX_DN)
            lx_up = _frac_to_dec(lx_q, _CTX_UP)
            ly_dn = _frac_to_dec(ly_q, _CTX_DN)
            ly_up = _frac_to_dec(ly_q, _CTX_UP)

            slx_up = _frac_to_dec(s_frac * lx_q, _CTX_UP)
            rly_up = _frac_to_dec(r_frac * ly_q, _CTX_UP)
            _, ex_u = _dec_expm1_interval(slx_up)
            _, ey_u = _dec_expm1_interval(rly_up)
            dx_l, _ = _dec_expm1_interval(lx_dn)
            _, dx_u = _dec_expm1_interval(lx_up)
            dy_l, _ = _dec_expm1_interval(ly_dn)
            _, dy_u = _dec_expm1_interval(ly_up)

            self.ex_hi[k] = _dec_to_float_up(ex_u)
            self.ey_hi[k] = _dec_to_float_up(ey_u)
            if lx_q > 0:
                # dx > 0, dy > 0, ex > 0, ey > 0
                if not (dx_l > 0 and dy_l > 0):
                    raise ValueError("degenerate positive test pair")
                self.dx_lo[k] = _dec_to_float_dn(dx_l)
                self.dy_lo[k] = _dec_to_float_dn(dy_l)
                self.neg_dx_hi[k] = 0.0
                self.neg_dy_hi[k] = 0.0
                self.denom_lo[k] = _dec_to_float_dn(_CTX_DN.multiply(dx_l, dy_l))
                self.denom_hi[k] = _dec_to_float_up(_CTX_UP.multiply(dx_u, dy_u))
            else:
                # dx < 0, dy < 0, ex in (-1, 0), ey in (-1, 0)
                if not (dx_u < 0 and dy_u < 0):
                    raise ValueError("degenerate negative test pair")
                self.dx_lo[k] = 0.0
                self.dy_lo[k] = 0.0
                # -dx > 0 is upper-bounded by -dx_l
                self.neg_dx_hi[k] = _dec_to_float_up(-dx_l)
                self.neg_dy_hi[k] = _dec_to_float_up(-dy_l)
                # dx * dy = (-dx) * (-dy) is lower-bounded by (-dx_u) * (-dy_u)
                self.denom_lo[k] = _dec_to_float_dn(_CTX_DN.multiply(-dx_u, -dy_u))
                self.denom_hi[k] = _dec_to_float_up(_CTX_UP.multiply(-dx_l, -dy_l))
                # Ensure ex_hi <= 0, ey_hi <= 0 (valid since true ex, ey < 0)
                if self.ex_hi[k] > 0.0:
                    self.ex_hi[k] = 0.0
                if self.ey_hi[k] > 0.0:
                    self.ey_hi[k] = 0.0
            if not (self.denom_lo[k] > 0.0 and math.isfinite(self.denom_lo[k])):
                raise ValueError("non-positive denominator bracket")

    def cell_upper(self, p1: np.ndarray, p2: np.ndarray, q1: np.ndarray, q2: np.ndarray) -> np.ndarray:
        """Fast floating-point estimate of the cell upper bound (heuristic only)."""
        best = np.minimum(np.minimum(p2, q2), p2 ** (1.0 / self.s) * q2 ** (1.0 / self.r))
        for k in range(len(self.ex)):
            if self.up[k]:
                pn, pl, qn, ql = p2, p1, q2, q1
            else:
                pn, pl, qn, ql = p1, p2, q1, q2
            norm = np.exp(np.log1p(pn * self.ex[k]) / self.s + np.log1p(qn * self.ey[k]) / self.r)
            val = (norm - 1.0 - pl * self.dx[k] - ql * self.dy[k]) / (self.dx[k] * self.dy[k])
            best = np.minimum(best, np.nan_to_num(val, nan=np.inf, posinf=np.inf))
        return best

    def _test_upper_rigorous(
        self, k: int, p1: np.ndarray, p2: np.ndarray, q1: np.ndarray, q2: np.ndarray
    ) -> np.ndarray:
        """Provably sound upper bound on B_k(p, q) over [p1, p2] x [q1, q2]."""
        if self.up[k]:
            # x > 1, y > 1: ex > 0, ey > 0, dx > 0, dy > 0.
            # Norm grows with p, q -> use p2, q2 and ex_hi, ey_hi, inv_s_hi, inv_r_hi.
            u_hi = _mul_up(p2, self.ex_hi[k])
            v_hi = _mul_up(q2, self.ey_hi[k])
            lp_hi = np.maximum(0.0, log1p_up(u_hi))
            lq_hi = np.maximum(0.0, log1p_up(v_hi))
            arg_hi = _add_up(_mul_up(lp_hi, self.inv_s_hi), _mul_up(lq_hi, self.inv_r_hi))
            norm_hi = exp_up(arg_hi)
            # Subtract 1 + p1 * dx + q1 * dy -> lower-bound what is subtracted!
            lin_lo = _add_dn(1.0, _add_dn(np.maximum(0.0, _mul_dn(p1, self.dx_lo[k])),
                                          np.maximum(0.0, _mul_dn(q1, self.dy_lo[k]))))
            num_hi = _sub_up(norm_hi, lin_lo)
        else:
            # x < 1, y < 1: ex in (-1, 0), ey in (-1, 0), dx < 0, dy < 0.
            # p * ex <= p1 * ex_hi <= 0 (since p >= p1 >= 0 and ex <= ex_hi <= 0).
            # log1p(p * ex) <= lp_hi <= 0; multiplying <= 0 by 1/s is maximized by inv_s_lo!
            u_hi = np.minimum(0.0, _mul_up(p1, self.ex_hi[k]))
            v_hi = np.minimum(0.0, _mul_up(q1, self.ey_hi[k]))
            lp_hi = np.minimum(0.0, log1p_up(u_hi))
            lq_hi = np.minimum(0.0, log1p_up(v_hi))
            arg_hi = _add_up(_mul_up(lp_hi, self.inv_s_lo), _mul_up(lq_hi, self.inv_r_lo))
            norm_hi = exp_up(arg_hi)
            # -pl * dx - ql * dy = p * (-dx) + q * (-dy) <= p2 * neg_dx_hi + q2 * neg_dy_hi
            add_lin_hi = _add_up(_mul_up(p2, self.neg_dx_hi[k]), _mul_up(q2, self.neg_dy_hi[k]))
            num_hi = _add_up(_sub_up(norm_hi, 1.0), add_lin_hi)

        # Divide by dx * dy > 0: if num_hi >= 0 divide by denom_lo, else divide by denom_hi.
        val_hi = np.where(
            num_hi >= 0.0,
            _div_up(num_hi, self.denom_lo[k]),
            _div_up(num_hi, self.denom_hi[k]),
        )
        return np.where(np.isnan(val_hi), np.inf, val_hi)

    def cell_upper_rigorous(
        self, p1: np.ndarray, p2: np.ndarray, q1: np.ndarray, q2: np.ndarray
    ) -> np.ndarray:
        """Provably sound outward-rounded upper bound on Zub over [p1, p2] x [q1, q2]."""
        best = np.minimum(p2, q2)
        # Indicator bound p2^(1/s) * q2^(1/r) = exp(ln(p2)/s + ln(q2)/r).
        # Since p2, q2 in [0, 1], ln(p2) <= 0, so multiply by inv_s_lo, inv_r_lo for upper bound.
        lp2 = np.minimum(0.0, _log_pos_up(p2))
        lq2 = np.minimum(0.0, _log_pos_up(q2))
        ind_hi = exp_up(_add_up(_mul_up(lp2, self.inv_s_lo), _mul_up(lq2, self.inv_r_lo)))
        best = np.minimum(best, np.where(np.isnan(ind_hi), np.inf, ind_hi))
        for k in range(len(self.ex_hi)):
            best = np.minimum(best, self._test_upper_rigorous(k, p1, p2, q1, q2))
        return best

    def filter_unproved_rigorous(
        self,
        p1: np.ndarray,
        p2: np.ndarray,
        q1: np.ndarray,
        q2: np.ndarray,
        rhs_lo: np.ndarray,
    ) -> np.ndarray:
        """Return boolean mask of cells NOT rigorously proved to satisfy Zub <= rhs_lo.

        Uses fast double precision ONLY to propose a single candidate witness bound k*
        for each cell, then checks EVERY discarded cell with 100% sound outward-rounded
        interval arithmetic on its witness bound.  Cells with no fast witness or failing
        the rigorous witness check remain marked unproved (and are split), so fast
        floating point can never pass a cell.
        """
        n = p1.size
        if n == 0:
            return np.zeros(0, dtype=bool)

        # witness codes: -99 = unproved, -2 = min(p2, q2) (exact), -1 = indicator, k >= 0 = test k.
        witness = np.full(n, -99, dtype=np.int32)

        # 1. Exact trivial bound min(p2, q2) <= rhs_lo (already 100% rigorous).
        triv_ok = np.minimum(p2, q2) <= rhs_lo
        witness[triv_ok] = -2
        idx = np.flatnonzero(~triv_ok)
        if idx.size == 0:
            return np.zeros(n, dtype=bool)

        # 2. Fast witness search (heuristic only; every candidate is rigorously re-verified below).
        rhs_target = rhs_lo[idx]
        ind_fast = (p2[idx] ** (1.0 / self.s)) * (q2[idx] ** (1.0 / self.r))
        hit = ind_fast <= rhs_target
        if np.any(hit):
            witness[idx[hit]] = -1
            idx = idx[~hit]
            rhs_target = rhs_target[~hit]

        for k in range(len(self.ex)):
            if idx.size == 0:
                break
            if self.up[k]:
                pn, pl, qn, ql = p2[idx], p1[idx], q2[idx], q1[idx]
            else:
                pn, pl, qn, ql = p1[idx], p2[idx], q1[idx], q2[idx]
            with np.errstate(over="ignore", invalid="ignore"):
                norm = np.exp(np.log1p(pn * self.ex[k]) / self.s + np.log1p(qn * self.ey[k]) / self.r)
                val = (norm - 1.0 - pl * self.dx[k] - ql * self.dy[k]) / (self.dx[k] * self.dy[k])
            hit = np.isfinite(val) & (val <= rhs_target)
            if np.any(hit):
                witness[idx[hit]] = k
                idx = idx[~hit]
                rhs_target = rhs_target[~hit]

        # 3. Rigorous outward-rounded verification of EVERY proposed witness.
        # Indicator witness (witness == -1):
        ind_cells = np.flatnonzero(witness == -1)
        if ind_cells.size > 0:
            lp2 = np.minimum(0.0, _log_pos_up(p2[ind_cells]))
            lq2 = np.minimum(0.0, _log_pos_up(q2[ind_cells]))
            ind_hi = exp_up(_add_up(_mul_up(lp2, self.inv_s_lo), _mul_up(lq2, self.inv_r_lo)))
            failed = ~(ind_hi <= rhs_lo[ind_cells])
            if np.any(failed):
                witness[ind_cells[failed]] = -99

        # Two-point test witnesses (witness >= 0), grouped by test index k:
        test_cells = np.flatnonzero(witness >= 0)
        if test_cells.size > 0:
            w_sub = witness[test_cells]
            order = np.argsort(w_sub, kind="mergesort")
            sorted_cells = test_cells[order]
            sorted_k = w_sub[order]
            uniq_k, starts = np.unique(sorted_k, return_index=True)
            ends = np.append(starts[1:], sorted_k.size)
            for k_val, s_i, e_i in zip(uniq_k, starts, ends):
                g = sorted_cells[s_i:e_i]
                val_hi = self._test_upper_rigorous(int(k_val), p1[g], p2[g], q1[g], q2[g])
                failed = ~(val_hi <= rhs_lo[g])
                if np.any(failed):
                    witness[g[failed]] = -99

        return witness == -99

    def at(self, p: np.ndarray, q: np.ndarray) -> np.ndarray:
        return self.cell_upper(p, p, q, q)


def rhs_lower_rigorous(
    lu: float, lq: float, mu: float, p1: np.ndarray, q1: np.ndarray
) -> np.ndarray:
    """Provably sound lower bound on lu * p1 + lq * q1 + mu * p1 * q1 (all inputs >= 0)."""
    t1 = np.maximum(0.0, _mul_dn(lu, p1))
    t2 = np.maximum(0.0, _mul_dn(lq, q1))
    t3 = np.maximum(0.0, _mul_dn(np.maximum(0.0, _mul_dn(mu, p1)), q1))
    return np.maximum(0.0, _add_dn(np.maximum(0.0, _add_dn(t1, t2)), t3))


def compute_h_lower_rigorous(s: float, r: float, lu: float, lq: float) -> float:
    """Compute a provably sound float64 lower bound h_lo in [0, 1] such that
    for all p, q in [0, h_lo],  p^(1/s) * q^(1/r) <= lu * p + lq * q."""
    s_q = Fraction(s)
    r_q = Fraction(r)
    a_q = Fraction(1) / s_q
    b_q = Fraction(1) / r_q
    sum_ab = a_q + b_q
    if sum_ab <= 1:
        return 0.0
    excess_q = sum_ab - 1
    wa_q = a_q / sum_ab
    wb_q = b_q / sum_ab
    lu_q = Fraction(lu)
    lq_q = Fraction(lq)
    if lu_q <= 0 or lq_q <= 0:
        return 0.0

    # Target: h^excess <= min(lu/wa, lq/wb) = M_q.
    M_q = min(lu_q / wa_q, lq_q / wb_q)
    if M_q >= 1:
        return 1.0

    # Compute conservative lower bound h_lo = exp(ln(M_q) / excess) in 60-digit Decimal.
    M_dn = _frac_to_dec(M_q, _CTX_DN)
    lnM_dn, _ = _dec_ln_interval(M_dn)  # lnM_dn < 0
    ex_dn = _frac_to_dec(excess_q, _CTX_DN)  # dividing negative by smaller positive -> more negative (lower)
    exponent_dn = _CTX_DN.divide(lnM_dn, ex_dn)
    h_dec_lo, _ = _dec_exp_interval(exponent_dn)
    h_lo = _dec_to_float_dn(h_dec_lo)
    if h_lo <= 0.0:
        return 0.0
    h_lo = min(1.0, h_lo)

    # Explicit forward verification in 60-digit Decimal: h_lo^excess * max(wa/lu, wb/lq) <= 1.
    # Equivalently, exp(excess * ln(h_lo)) <= M_dn.
    while h_lo > 0.0:
        h_q = Fraction(h_lo)
        _, ln_h_up = _dec_ln_interval(_frac_to_dec(h_q, _CTX_UP))
        # ln_h_up <= 0; multiply by ex_dn (smaller positive) -> less negative (upper bound on excess * ln(h))
        _, pow_up = _dec_exp_interval(_CTX_UP.multiply(ex_dn, ln_h_up))
        if pow_up <= M_dn:
            return h_lo
        h_lo = math.nextafter(h_lo, 0.0)
    return 0.0


def verify_dual_exact(inst: ExactInstance, lu: float, lq: float, mu: float) -> bool:
    """Verify lu > 0, lq > 0, mu >= 0 and lu*w_u + lq*w_q + mu*w_2 < w_1 in exact Fraction arithmetic."""
    if not (math.isfinite(lu) and math.isfinite(lq) and math.isfinite(mu)):
        return False
    if lu <= 0.0 or lq <= 0.0 or mu < 0.0:
        return False
    wq, wu, w1, w2 = inst
    lhs = Fraction(lu) * wu + Fraction(lq) * wq + Fraction(mu) * w2
    return lhs < w1


def verify_theta_tail_exact(inst: ExactInstance, rho: Fraction, theta_max: Fraction) -> bool:
    """Verify V_DD(theta) < rho for all theta in [theta_max, 1) via the scale-invariant floor
    kappa_1 = (w_1 - w_2) / sqrt((w_u - w_2)(w_q - w_2)).

    Equivalent to (1 - theta_max) * ((w_u - w_2)(w_q - w_2) - (w_1 - w_2)^2) < rho * (w_1 - w_2)^2,
    which is a pure exact Fraction inequality (no square roots needed!).
    """
    wq, wu, w1, w2 = inst
    if not (w1 > w2 and wu > w2 and wq > w2):
        return False
    num_sq = (w1 - w2) ** 2
    den_sq = (wu - w2) * (wq - w2)
    if num_sq >= den_sq:
        # kappa_1 >= 1 -> A_DD = R_{\ge 0}^2 (trivial)
        return True
    # (1 - kappa_1^2) / kappa_1^2 = (den_sq - num_sq) / num_sq
    return (Fraction(1) - theta_max) * (den_sq - num_sq) < rho * num_sq


def solve_multipliers(inst: Instance, bounds: Bounds) -> Optional[Tuple[float, float, float, float]]:
    """Propose multipliers (lu, lq, mu) and slack factor w_1 / (dual value) via LP."""
    wq, wu, w1, w2 = inst
    grid = np.unique(np.concatenate([np.geomspace(1e-7, 1.0, 85), np.linspace(0.0, 1.0, 41)]))
    p, q = (a.ravel() for a in np.meshgrid(grid, grid, indexing="ij"))
    zub = bounds.at(p, q)
    keep = zub > 0
    a_ub = -np.stack([p[keep], q[keep], p[keep] * q[keep]], axis=1)
    res = linprog([wu, wq, w2], A_ub=a_ub, b_ub=-zub[keep], bounds=[(0, None)] * 3, method="highs")
    if not res.success or res.fun >= w1 or min(res.x[0], res.x[1]) <= 0:
        return None
    return float(res.x[0]), float(res.x[1]), float(res.x[2]), w1 / float(res.fun)


def verify(bounds: Bounds, lu: float, lq: float, mu: float, max_cells: int = 4_000_000) -> Tuple[bool, int]:
    """Rigorous outward-rounded branch-and-bound for Zub <= lu*p + lq*q + mu*p*q on [0, 1]^2."""
    h_lo = compute_h_lower_rigorous(bounds.s, bounds.r, lu, lq)
    if h_lo <= 0.0:
        return False, 0

    # Initial 32 x 32 grid: all edges k / 32 are exact IEEE-754 dyadic rationals.
    n0 = 32
    edges = np.arange(n0 + 1, dtype=np.float64) / float(n0)
    p1, q1 = (v.ravel() for v in np.meshgrid(edges[:-1], edges[:-1], indexing="ij"))
    p2 = p1 + (1.0 / float(n0))
    q2 = q1 + (1.0 / float(n0))
    total = 0

    # Max depth 45 ensures 1 / (32 * 2^45) = 2^-50, so every midpoint 0.5*(a+b) is exact in float64.
    for _ in range(45):
        inside = (p2 <= h_lo) & (q2 <= h_lo)
        p1, p2, q1, q2 = p1[~inside], p2[~inside], q1[~inside], q2[~inside]
        if p1.size == 0:
            return True, total
        total += p1.size
        if total > max_cells:
            return False, total

        # Sound rigorous check on all active cells (early-exits per test for speed).
        rhs_lo = rhs_lower_rigorous(lu, lq, mu, p1, q1)
        bad = bounds.filter_unproved_rigorous(p1, p2, q1, q2, rhs_lo)
        p1, p2, q1, q2 = p1[bad], p2[bad], q1[bad], q2[bad]
        if p1.size == 0:
            return True, total

        pm = 0.5 * (p1 + p2)
        qm = 0.5 * (q1 + q2)
        # Ensure exact subdivision (never stall on non-splitting endpoints).
        if not (np.all((pm > p1) & (pm < p2)) and np.all((qm > q1) & (qm < q2))):
            return False, total
        p1, p2, q1, q2 = (
            np.concatenate([p1, pm, p1, pm]), np.concatenate([pm, p2, pm, p2]),
            np.concatenate([q1, q1, qm, qm]), np.concatenate([qm, qm, q2, q2]),
        )
    return False, total


def certify_interval(
    inst: Sequence[Num],
    rho: Num,
    ta: Num,
    tb: Num,
) -> Optional[dict]:
    """Rigorously certify V_DD(theta) < rho for all theta in [ta, tb]."""
    inst_q = to_exact_instance(inst)
    rho_q = rho if isinstance(rho, Fraction) else Fraction(rho)
    ta_q = ta if isinstance(ta, Fraction) else Fraction(ta)
    tb_q = tb if isinstance(tb, Fraction) else Fraction(tb)
    if tb_q - ta_q >= rho_q or ta_q <= 0 or tb_q >= 1:
        return None

    inst_f = tuple(float(x) for x in inst_q)
    rho_f = float(rho_q)
    tests = choose_tests(inst_f, round(0.5 * (float(ta_q) + float(tb_q)), 2), rho_f)
    if not tests:
        return None

    # Rigorous float64 upper bounds on s_exact = 1/(1 - tb + rho) and r_exact = 1/ta.
    s_exact_q = Fraction(1) / (Fraction(1) - tb_q + rho_q)
    r_exact_q = Fraction(1) / ta_q
    s_hi = _dec_to_float_up(_frac_to_dec(s_exact_q, _CTX_UP))
    r_hi = _dec_to_float_up(_frac_to_dec(r_exact_q, _CTX_UP))
    if not (Fraction(s_hi) >= s_exact_q and Fraction(r_hi) >= r_exact_q):
        return None

    bounds = Bounds(tests, s=s_hi, r=r_hi)
    sol = solve_multipliers(inst_f, bounds)
    if sol is None:
        return None
    lu, lq, mu, slack = sol
    scale = math.sqrt(slack)
    lu_s, lq_s, mu_s = lu * scale, lq * scale, mu * scale
    if not verify_dual_exact(inst_q, lu_s, lq_s, mu_s):
        return None
    ok, cells = verify(bounds, lu_s, lq_s, mu_s)
    if not ok:
        return None
    return {
        "ta": float(ta_q),
        "tb": float(tb_q),
        "ta_exact": ta_q,
        "tb_exact": tb_q,
        "tests": len(tests),
        "cells": cells,
        "slack": slack,
        "multipliers": (lu_s, lq_s, mu_s),
    }


def certify_balanced(inst: Sequence[Num], rho: Num, verbose: bool = True) -> bool:
    """Rigorously certify that (rho, rho) lies in A_DD of the instance."""
    start = time.time()
    inst_q = to_exact_instance(inst)
    rho_q = rho if isinstance(rho, Fraction) else Fraction(rho)
    theta_max = Fraction(10**9 - 1, 10**9)

    if not verify_theta_tail_exact(inst_q, rho_q, theta_max):
        if verbose:
            print("    FAILED exact theta tail check on [1 - 1e-9, 1)")
        return False

    span = theta_max - rho_q
    if span <= 0:
        return True
    stack = [
        (rho_q + span * k / 24, rho_q + span * (k + 1) / 24)
        for k in range(24)
    ][::-1]
    done: List[dict] = []
    min_width = Fraction(1, 5000)  # 2e-4
    while stack:
        ta, tb = stack.pop()
        cert = certify_interval(inst_q, rho_q, ta, tb)
        if cert is None:
            if tb - ta < min_width:
                if verbose:
                    print(f"    FAILED at theta in [{float(ta):.5f}, {float(tb):.5f}]")
                return False
            mid = (ta + tb) / 2
            stack.extend([(mid, tb), (ta, mid)])
        else:
            done.append(cert)

    # Verify exact gapless tiling of [rho_q, theta_max].
    done_sorted = sorted(done, key=lambda c: c["ta_exact"])
    assert done_sorted[0]["ta_exact"] == rho_q
    assert done_sorted[-1]["tb_exact"] == theta_max
    for prev, nxt in zip(done_sorted, done_sorted[1:]):
        assert prev["tb_exact"] == nxt["ta_exact"]

    if verbose:
        worst = min(done, key=lambda c: c["slack"])
        print(
            f"    RIGOROUSLY CERTIFIED (interval arithmetic) with {len(done)} theta intervals, "
            f"{sum(c['cells'] for c in done)} cells, smallest slack factor {worst['slack']:.4f} "
            f"near theta = {worst['ta']:.3f}, {time.time() - start:.1f} s"
        )
    return True


# Tightest targets with exact rational parameters, matching Table tab:jaccard and Section 6.2.
TIGHT = [
    ("subset benchmark, earlier 0.2858", (Fraction(1, 10), Fraction(2, 10), Fraction(1, 10), Fraction(5, 100)), Fraction(267, 1000)),
    ("sparse benchmark, earlier 0.1103", (Fraction(1, 1000), Fraction(9, 10000), Fraction(8, 10000), Fraction(2, 10000)), Fraction(985, 10000)),
    ("Jaccard (0.5, 0.1), earlier 0.2378", jaccard_exact(Fraction(5, 10), Fraction(1, 10)), Fraction(220, 1000)),
    ("Jaccard (0.7, 0.1), earlier 0.1138", jaccard_exact(Fraction(7, 10), Fraction(1, 10)), Fraction(1042, 10000)),
    ("Jaccard (0.9, 0.1), earlier 0.0317", jaccard_exact(Fraction(9, 10), Fraction(1, 10)), Fraction(30, 1000)),
    ("Jaccard (0.3, 0.1), earlier 0.4535", jaccard_exact(Fraction(3, 10), Fraction(1, 10)), Fraction(440, 1000)),
    ("Jaccard (0.7, 0.2), earlier 0.1525", jaccard_exact(Fraction(7, 10), Fraction(2, 10)), Fraction(150, 1000)),
]

JACCARD_TABLE_ALL = [
    ("subset benchmark, earlier 0.2858", (Fraction(1, 10), Fraction(2, 10), Fraction(1, 10), Fraction(5, 100)), Fraction(267, 1000)),
    ("sparse benchmark, earlier 0.1103", (Fraction(1, 1000), Fraction(9, 10000), Fraction(8, 10000), Fraction(2, 10000)), Fraction(985, 10000)),
    ("Jaccard (0.3, 0.1), earlier 0.4535", jaccard_exact(Fraction(3, 10), Fraction(1, 10)), Fraction(440, 1000)),
    ("Jaccard (0.5, 0.1), earlier 0.2378", jaccard_exact(Fraction(5, 10), Fraction(1, 10)), Fraction(220, 1000)),
    ("Jaccard (0.6, 0.1), earlier 0.1687", jaccard_exact(Fraction(6, 10), Fraction(1, 10)), Fraction(1552, 10000)),
    ("Jaccard (0.7, 0.1), earlier 0.1138", jaccard_exact(Fraction(7, 10), Fraction(1, 10)), Fraction(1042, 10000)),
    ("Jaccard (0.8, 0.1), earlier 0.0691", jaccard_exact(Fraction(8, 10), Fraction(1, 10)), Fraction(625, 10000)),
    ("Jaccard (0.9, 0.1), earlier 0.0317", jaccard_exact(Fraction(9, 10), Fraction(1, 10)), Fraction(30, 1000)),
    ("Jaccard (0.5, 0.2), earlier 0.3333", jaccard_exact(Fraction(5, 10), Fraction(2, 10)), Fraction(3258, 10000)),
    ("Jaccard (0.7, 0.2), earlier 0.1525", jaccard_exact(Fraction(7, 10), Fraction(2, 10)), Fraction(150, 1000)),
    ("Jaccard (0.3, 0.05), earlier 0.3287", jaccard_exact(Fraction(3, 10), Fraction(5, 100)), Fraction(3214, 10000)),
    ("Jaccard (0.5, 0.05), earlier 0.1724", jaccard_exact(Fraction(5, 10), Fraction(5, 100)), Fraction(1663, 10000)),
    ("Jaccard (0.7, 0.05), earlier 0.0825", jaccard_exact(Fraction(7, 10), Fraction(5, 100)), Fraction(789, 10000)),
    ("Jaccard (0.3, 0.02), earlier 0.2386", jaccard_exact(Fraction(3, 10), Fraction(2, 100)), Fraction(2376, 10000)),
    ("Jaccard (0.5, 0.02), earlier 0.1251", jaccard_exact(Fraction(5, 10), Fraction(2, 100)), Fraction(1240, 10000)),
    ("Jaccard (0.7, 0.02), earlier 0.0599", jaccard_exact(Fraction(7, 10), Fraction(2, 100)), Fraction(592, 10000)),
]


def main() -> None:
    if "--jaccard-table" in sys.argv:
        cases = JACCARD_TABLE_ALL
    elif "--tight" in sys.argv:
        cases = TIGHT
    elif len(sys.argv) == 6:
        cases = [("command line", tuple(Fraction(v) for v in sys.argv[1:5]), Fraction(sys.argv[5]))]
    else:
        cases = [
            ("subset benchmark", (Fraction(1, 10), Fraction(2, 10), Fraction(1, 10), Fraction(5, 100)), Fraction(275, 1000)),
            ("sparse benchmark", (Fraction(1, 1000), Fraction(9, 10000), Fraction(8, 10000), Fraction(2, 10000)), Fraction(104, 1000)),
            ("Jaccard (0.5, 0.1)", jaccard_exact(Fraction(5, 10), Fraction(1, 10)), Fraction(228, 1000)),
        ]
    all_ok = True
    for name, inst, rho in cases:
        print(f"{name}: target balanced exponent {float(rho)}")
        ok = certify_balanced(inst, rho)
        all_ok = all_ok and ok
    if not all_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()
