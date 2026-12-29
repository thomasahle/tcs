"""Approximate orthogonal vectors and furthest neighbour in Hamming space as DNNS.

Problems (Andoni, Jiang, Zharkov, STOC 2026, arXiv:2612.23332, Definitions 1.1
and 1.2; they list optimal data-dependent exponents and data-dependent lower
bounds for both as open problems):

  c-FNS  return a point at distance >= R / c when some point is at distance R.
  c-OV   if some p* has p* . q = 0, return p with |p - q| >= (|p| + |q|) / c,
         i.e. p . q <= t (|p| + |q|) / 2 with t = 1 - 1/c.

Both are near-neighbour problems for the complemented query, so they are
set-similarity instances (w_q, w_u, w_1, w_2) with far overlap w_2 *below* the
random level w_q w_u (the far points are anti-correlated with the query).  For
c-OV with data weight w_p and query weight v (fractions of d):

    (w_q, w_u, w_1, w_2) = (1 - v, w_p, w_p, w_p - t (w_p + v) / 2).

Statements checked here.

(1) Two-sided correlation floor (proved; Cauchy-Schwarz with either pairing of
    the four cells).  Every valid hidden-label mixture has an atom whose
    indicator correlation is at least

        rho = (w_1 - w_2) / sqrt(min{(w_u - w_2)(w_q - w_2),
                                     w_2 (1 - w_u - w_q + w_2)}),

    so L_Gauss(rho) is contained in A_DD, and A_DD is everything if rho > 1.
    The second term is the smaller one exactly when w_2 < w_q w_u.  For c-OV
    with equal weights it gives rho = c - 1, for unequal weights more.

(2) Matching adversary for c-OV with equal weights w <= 1 - 1/c: weight
    w c / (c - 1) on the disjointness law D(a), a = 1 - 1/c, with
    P(1,0) = P(0,1) = a, P(0,0) = 1 - 2a, and the rest on the atom (0, 0).  So
    A_DD is contained in L(D(a)) (rigorous: this is the lower bound).  The LP
    over all mixtures returns exactly this mixture (numerical: equality).

(3) D(a) has correlation c - 1 and is hypercontractive at (c, c).  Proof: with
    f = (1, t), gamma = a / (1 - a), the derivative of the gap of the inequality
    in `balanced_contact` has the sign of an increasing function h with
    h(1) = 0, because h'(t) is a positive multiple of the Bernoulli expression
    t^(1+gamma) - (1+gamma) t + gamma >= 0.  So
    the balanced exponent of c-OV is exactly 2/c - 1, the same as for c-FNS.
    Away from balance L(D(a)) is strictly larger than L_Gauss(c - 1); at
    near-linear space the exponent is 1 - s*, with s* the strong data
    processing constant of D(a), against 1 - (c - 1)^2.

(3') Near-linear space and constant query time, proved.  Write the atoms in
    the original coordinates as (p, q) = (P(U=1), P(Q=1)); every atom has
    P(U=1, Q=1) = 0 because the close law does.  The constraints are
    sum pi p = w_p, sum pi q = v, sum pi p q >= t.  An atom that is
    hypercontractive at (r, s) passes the indicator test with f = 1[U=1],
    g = 1[Q=0]:  q <= 1 - p^tau, tau = r/s' = 1 - V/theta.  Let nu be the
    probability measure pi p / w_p.  Then E_nu[q] >= t / w_p and
    E_nu[q / p] <= v / w_p, so for every lambda >= 0

        t / w_p <= E_nu[q] <= lambda v / w_p + sup_p (1 - p^tau)(1 - lambda/p).

    The function under the sup has a single critical point, and for
    tau* = log(1 / (1 - t/w_p)) / log(v / t) and the lambda that puts it at
    p = t / v the right-hand side is exactly t / w_p.  For tau < tau* it is
    smaller, a contradiction.  Hence V_DD(theta) <= theta (1 - tau*), that is,
    (rho_q, rho_u) = (1 - tau*, 0) lies in A_DD.  The same argument with the two
    sides swapped gives (0, 1/tau~ - 1), tau~ = log(1/(1 - t/v)) / log(w_p / t).
    For equal weights 1 - tau* = log(1/(c-1)) / log(c/(c-1)), about
    delta / ln 2 for c = 2 - delta.

    Tightness, proved.  For a disjointness law with P(U=1) = p, P(Q=1) = q,
    p + q <= 1, the strong data processing constant is

        s* = sup_x d(y(x) || q) / d(x || p) = log(1 - q) / log(p),
        y(x) = (1 - x) q / (1 - p),

    attained at the point mass x = 1.  Proof: G(x) = s* d(x || p) - d(y(x) || q)
    vanishes at x = 1 and to second order at x = p, and G'' has the sign of the
    decreasing linear function s* (1 - b) - b (1 - s*) x, b = q / (1 - p).  So G
    is convex and then concave, and G >= 0 follows once G''(p) >= 0, which reads
    m(1 - q) >= m(p) for the increasing function m(z) = z log(1/z) / (1 - z).
    With (p, q) = (t / v, t / w_p), the atom of item (2), s* = tau*.  Every
    hypercontractive pair has r / s' >= s* and the ratio tends to s* (Ahlswede
    and Gacs), so no point (rho_q, 0) with rho_q < 1 - tau* lies in L of that
    atom.  The mixture of item (2) is valid for w_p v <= t <= w_p v / (w_p + v).

(5) Minimum inner product with equal weights (furthest neighbour among sets of
    one size).  Density w, answer overlap <= s1, forbidden overlap >= s2, with
    w^2 <= s2 and s2 (2w - s1) <= w^2 (true whenever s2 <= w/2).  The floor of
    item (1) is rho = (s2 - s1) / (w - s2) = c - 1, c the ratio of the two
    Hamming distances.  The two-class mixture with weight w^2/s2 on the
    symmetric law with marginal s2/w and overlap s1 s2 / w^2 is valid, and that
    law has correlation -rho.  Lemma, proved: every two-state Markov kernel K
    with K(0,1) - K(1,1) = rho in (0, 1) satisfies

        ||K f||_{1 + 1/rho} <= ||f||_{1 + rho}

    in its stationary measure.  (For a positive eigenvalue this fails unless
    the measure is uniform.)  Proof: for f = (1, t) the derivative of
    log||Kf|| - log||f|| has the sign of X0^(1/rho) N0 - X1^(1/rho) N1, with
    X_i = 1 - a_i + a_i t, N1 = a0 t^rho - a1, N0 = (1 - a1) - (1 - a0) t^rho;
    where both N are positive this is the sign of -H, H(1) = 0, and H' is a
    positive multiple of

        W(t) = rho^2 X0 X1 - t^(1 - rho) N0 N1,

    which has W(1) = W'(1) = 0, W''(1) = rho^2 (1 - rho^2) and t^(1+rho) W''(t)
    non-decreasing, so W >= 0.  For a1 = 0 this is Bernoulli's inequality, the
    case of item (3).  Hence the balanced exponent is exactly 2/c - 1 for every
    density.  `negative_kernel_gap` and `min_ip` check this numerically.
    If s2 >= w/2 more is true: the mixture with weights 4(w - s2) on the
    symmetric law with marginals 1/2 and overlap (s1 - 2 s2 + w) / (4 (w - s2)),
    2 s2 - w on (1,1) and the rest on (0,0) is valid (needs 1 - 3w + 2 s2 >= 0
    and c <= 2), its middle atom is a binary symmetric law with correlation
    -(c - 1), so A_DD = L_Gauss(c - 1) on the whole trade-off (Bonami-Beckner).
    A consequence of the lemma for random instances: Supermajorities on
    (w_q, w_u, w_1, w_2) = (1 - w, w, w - s1, w (1 - w)) has balanced exponent
    (1 - r) / (1 + r), r = (w^2 - s1) / (w (1 - w)); the routine in
    `gapss_condensed.py` agrees to four digits.

(6) Subset queries (w_1 = w_q <= w_u, w_2 >= w_q w_u): the two ends of the
    trade-off, lower bounds for data-dependent structures.  Every atom of a
    valid mixture is a disjointness law after complementing the data, so its
    data processing constants are known in closed form (item (3')).  The
    one-core mixture (an atom plus the point (U, Q) = (1, 1)) gives

        rho_q >= log((1-w_q)/(1-w_u)) / log((1-w_q)/(1-w_u-w_q+w_2))  at rho_u = 0,

    and the zero-core mixture (an atom plus (U, Q) = (0, 0)) gives

        rho_u >= log(w_u/w_q) / log(w_q/w_2)                           at rho_q = 0.

    Supermajorities attains both (numerically, `subset_end_points` against
    `compute_gapss_frontier.di_worker`), so data dependence gains nothing at
    the two ends of subset search; the gain is in the middle of the curve.

(4) c-FNS: A_DD = L_Gauss(c - 1) for R / c <= 1/2 and c <= 2 (two-atom mixture
    with an anti-correlated BSC; both directions rigorous), everything for
    c > 2.  Its near-linear-space end c (2 - c) is the static query bound of
    Hajiaghayi and Monemizadeh (arXiv:2611.17050, Corollary E.1; Hamming
    2 - theta gives 2 theta - theta^2), and their filter trade-off for dynamic
    diameter *updates* is the same curve up to the balanced point.  Their
    implicit-search exponent chi_c = 2 - sqrt(1 + 3 (c-1)^2) improves diameter
    updates near linear space; it is not a query bound (their Table 1).

Run from `scripts/`:  python approx_ov.py   (about two minutes with the LP)
"""

from __future__ import annotations

import math
import sys
from typing import Tuple

import numpy as np
from scipy.optimize import brentq, minimize_scalar

import compute_gapss_frontier as G
import gapss_condensed as C

Instance = Tuple[float, float, float, float]


def ov_instance(w_p: float, v: float, c: float) -> Instance:
    """Set-similarity instance of c-OV for data weight w_p and query weight v."""
    assert w_p + v <= 1.0, "an orthogonal pair needs w_p + v <= 1"
    t = (1.0 - 1.0 / c) * (w_p + v) / 2.0
    assert t < min(w_p, v), "otherwise every point is a valid answer"
    return (1.0 - v, w_p, w_p, w_p - t)


def two_sided_floor(wq: float, wu: float, w1: float, w2: float) -> Tuple[float, float]:
    """The two Cauchy-Schwarz correlation floors (correlated, anti-correlated)."""
    rho_a = (w1 - w2) / math.sqrt((wu - w2) * (wq - w2))
    rest = w2 * (1.0 - wu - wq + w2)
    rho_b = (w1 - w2) / math.sqrt(rest) if rest > 0 else math.inf
    return rho_a, rho_b


def ov_end_points(w_p: float, v: float, c: float) -> Tuple[float, float]:
    """Proved end points for c-OV: (rho_q at rho_u = 0, rho_u at rho_q = 0)."""
    t = (1.0 - 1.0 / c) * (w_p + v) / 2.0
    if t * (w_p + v) >= w_p * v:      # no valid mixture
        return 0.0, 0.0
    tau_lin = math.log(1.0 / (1.0 - t / w_p)) / math.log(v / t)
    tau_fast = math.log(1.0 / (1.0 - t / v)) / math.log(w_p / t)
    return 1.0 - tau_lin, 1.0 / tau_fast - 1.0


def end_point_duality(w_p: float, v: float, c: float, factor: float) -> Tuple[float, float]:
    """Check of item (3') at tau = factor * tau*.

    Returns (dual, primal) divided by the required value t / w_p: the Lagrangian
    upper bound on E_nu[q] over mixtures whose atoms pass the indicator test, and
    the value of the best single atom.  Both are below 1 exactly when factor < 1.
    """
    t = (1.0 - 1.0 / c) * (w_p + v) / 2.0
    a1, beta = t / w_p, v / w_p
    tau = factor * math.log(1.0 / (1.0 - a1)) / math.log(v / t)
    grid = np.geomspace(1e-9, 1.0, 400001)

    def bound(lam: float) -> float:
        return lam * beta + float(np.max(np.maximum(0.0, (1.0 - grid ** tau) * (1.0 - lam / grid))))

    dual = minimize_scalar(bound, bounds=(0.0, 1.0), method="bounded", options={"xatol": 1e-12}).fun
    p_star = brentq(lambda x: (1.0 - x ** tau) / x - beta, 1e-12, 1.0)
    return dual / a1, beta * p_star / a1


def balanced_contact(a: float) -> Tuple[float, float]:
    """The two-point inequality behind item (3): D(a) is hypercontractive at (c, c).

    With c = 1/(1 - a) it reads, for all x >= 0,

        (1-a)^(1 - 1/a) ((1 - 2a) + a x)^(1/a) + a  <=  ((1-a) + a x^(1/(1-a)))^((1-a)/a).

    Returns the smallest relative gap on a grid and the quartic coefficient of the
    gap at x = 1, where the two sides agree to third order.
    """
    xs = np.concatenate([np.linspace(0.0, 3.0, 30001), np.geomspace(3.0, 1e6, 4000)])

    def gap(x: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
        lhs = (1 - a) ** (1 - 1 / a) * ((1 - 2 * a) + a * x) ** (1 / a) + a
        rhs = ((1 - a) + a * x ** (1 / (1 - a))) ** ((1 - a) / a)
        return rhs - lhs, rhs

    with np.errstate(over="ignore", invalid="ignore"):
        diff, rhs = gap(xs)
        rel = diff / rhs
    e = np.array([-0.02, 0.02])
    quartic = float(np.mean(gap(1.0 + e)[0] / e ** 4))
    return float(np.nanmin(rel)), quartic


def gauss_v(kappa: float, theta: float) -> float:
    """min of theta rho_q + (1 - theta) rho_u over L_Gauss(kappa)."""
    if kappa >= 1.0:
        return 0.0
    return theta * (1.0 - theta) * (1.0 - kappa ** 2) / (1.0 - theta + kappa ** 2 * theta)


def gauss_balanced(kappa: float) -> float:
    return max(0.0, (1.0 - kappa) / (1.0 + kappa))


def disjoint_law(c: float) -> Tuple[float, float, float]:
    """D(a), a = 1 - 1/c, as (p, q, z) for the complemented query."""
    a = 1.0 - 1.0 / c
    return a, 1.0 - a, a


def law_curve(law: Tuple[float, float, float]) -> Tuple[float, float, float]:
    """(balanced exponent, near-linear-space rho_q, rho_u at rho_q = 0) of a law."""
    bal = C.maximize(lambda th: C.v_ind(*law, th), 0.02, 0.98)[0]
    lin = max(C.v_ind(*law, th) / th for th in (0.004, 0.01, 0.02, 0.04))
    fast = max(C.v_ind(*law, th) / (1.0 - th) for th in (0.96, 0.98, 0.99, 0.996))
    return bal, lin, fast


def negative_kernel_gap(a1: float, rho: float, log_t: np.ndarray) -> np.ndarray:
    """log ||K f||_{1 + 1/rho} - log ||f||_{1 + rho} for f = (1, exp(log_t)).

    K is the two-state kernel with K(1,1) = a1 and K(0,1) = a1 + rho, so its
    second eigenvalue is -rho; norms are in the stationary measure.  Item (5)
    says that the result is <= 0.  Requires 0 <= a1, a1 + rho <= 1, 0 < rho < 1.
    """
    a0 = a1 + rho
    if not (0.0 <= a1 and a0 <= 1.0 and 0.0 < rho < 1.0):
        raise ValueError("need 0 <= a1, a1 + rho <= 1 and 0 < rho < 1")
    p = a0 / (1.0 + rho)
    big, s = 1.0 + 1.0 / rho, 1.0 + rho
    with np.errstate(divide="ignore"):
        kf1 = np.logaddexp(np.log(1.0 - a1), np.log(a1) + log_t)
        kf0 = np.logaddexp(np.log(1.0 - a0), np.log(a0) + log_t)
    lhs = np.logaddexp(np.log(p) + big * kf1, np.log(1.0 - p) + big * kf0) / big
    rhs = np.logaddexp(np.log(1.0 - p), np.log(p) + s * log_t) / s
    return lhs - rhs


def min_ip(w: float, s1: float, s2: float) -> Tuple[float, float, Tuple[float, float, float]]:
    """(rho, balanced exponent, atom) for minimum inner product with equal weights, item (5).

    The atom is returned as (p, q, z) for the complemented query, the convention
    of `gapss_condensed.v_ind`.
    """
    if not (0.0 <= s1 < s2 < w < 1.0 and w * w <= s2 and s2 * (2.0 * w - s1) <= w * w):
        raise ValueError("need 0 <= s1 < s2, w^2 <= s2 and s2 (2w - s1) <= w^2")
    rho = (s2 - s1) / (w - s2)
    p0, x = s2 / w, s1 * s2 / (w * w)
    return rho, (1.0 - rho) / (1.0 + rho), (p0, 1.0 - p0, p0 - x)


def subset_end_points(wq: float, wu: float, w2: float) -> Tuple[float, float]:
    """Item (6): (rho_q at rho_u = 0, rho_u at rho_q = 0) for subset queries, w_1 = w_q.

    Both are 1 - s* resp. 1/s* - 1 of an atom of an explicit valid mixture.
    """
    if not (0.0 < w2 < wq <= wu < 1.0 and w2 >= wq * wu - 1e-15):
        raise ValueError("need 0 < w2 < wq <= wu < 1 and w2 >= wq wu")
    w_p, v, t = 1.0 - wu, wq, wq - w2                  # disjointness coordinates (data complemented)
    pi_one = w_p * (1.0 - v) / (w_p - t)               # one-core: the rest sits on (U, Q) = (1, 1)
    lin = 1.0 - sdpi_closed_form(w_p / pi_one, (v - 1.0 + pi_one) / pi_one)
    pi_zero = wq * wu / w2                             # zero-core: the rest sits on (U, Q) = (0, 0)
    p, q = 1.0 - wu / pi_zero, wq / pi_zero
    fast = math.log(q) / math.log(1.0 - p) - 1.0       # 1 / s*(Q -> U) - 1
    return lin, fast


def sdpi_closed_form(p: float, q: float) -> float:
    """s* = log(1 - q) / log(p) of the disjointness law with P(U=1) = p, P(Q=1) = q."""
    if not (0.0 < p < 1.0 and 0.0 < q < 1.0 and p + q <= 1.0 + 1e-12):
        raise ValueError("need 0 < p, q and p + q <= 1")
    return math.log(1.0 - q) / math.log(p)


def sdpi_constant(c: float) -> Tuple[float, float]:
    """Strong data processing constants of D(a) in both directions (they agree)."""
    a = 1.0 - 1.0 / c
    b = a / (1.0 - a)

    def kl(x: np.ndarray, y: float) -> np.ndarray:
        x = np.clip(x, 1e-300, 1.0)
        with np.errstate(divide="ignore", invalid="ignore"):
            first = np.where(x > 1e-299, x * np.log(x / y), 0.0)
            second = np.where(x < 1.0, (1.0 - x) * np.log((1.0 - x) / (1.0 - y)), 0.0)
        return first + second

    x = np.concatenate([np.linspace(0.0, 1.0, 200001), [a * (1 + 1e-4)]])
    x = x[np.abs(x - a) > 1e-9]
    ratio = kl((1.0 - x) * b, a) / kl(x, a)
    return float(np.max(ratio)), float(x[int(np.argmax(ratio))])


def hm_implicit(c: float) -> float:
    """Linear-space exponent chi_c of Hajiaghayi-Monemizadeh for dynamic diameter updates (not queries)."""
    g = c - 1.0
    return 2.0 - math.sqrt(1.0 + 3.0 * g * g)


def main() -> None:
    quick = "--quick" in sys.argv
    print("c-approximate OV with equal weights (any w <= 1 - 1/c), and c-FNS, in Hamming space")
    print("columns: balanced exponent / near-linear-space query exponent")
    print("    c   | ANN reduction | c-FNS = L_Gauss(c-1) | HM26 diam.upd | c-OV = L(D(1-1/c))   1-s*   CP point")
    for c in (1.1, 1.2, 1.35, 1.5, 1.7, 1.9, 1.97):
        k = c - 1.0
        bal, lin, _ = law_curve(disjoint_law(c))
        s_star, arg = sdpi_constant(c)
        cp = math.log(1.0 / (c - 1.0)) / math.log(c / (c - 1.0))
        print(
            f"  {c:.2f}  |  {1 / (2 * c - 1):.4f}       |  {gauss_balanced(k):.4f} / {1 - k * k:.4f}   |"
            f"  {hm_implicit(c):.4f}       |  {bal:.4f} / {lin:.4f}     {1 - s_star:.4f}   {cp:.4f}"
        )

    print()
    print("c-OV with unequal weights: proved floor rho = max(rho_A, rho_B) against c - 1")
    print("   w_p     v      c   | rho_A   rho_B  | balanced: floor  equal-weight 2/c-1 | Supermajorities | proved ends (rho_q, 0), (0, rho_u)")
    for w_p, v, c in (
        (0.2, 0.2, 1.5), (0.1, 0.3, 1.5), (0.08, 0.32, 1.5), (0.1, 0.2, 1.8),
        (0.05, 0.15, 1.2), (0.4, 0.4, 1.5), (0.45, 0.45, 1.8), (0.3, 0.6, 1.3),
    ):
        inst = ov_instance(w_p, v, c)
        ra, rb = two_sided_floor(*inst)
        rho = max(ra, rb)
        ends = ov_end_points(w_p, v, c)
        try:
            sm = f"{C.balanced_supermajorities(*inst):.4f}"
        except Exception as exc:  # the helper may not cover anti-correlated instances
            sm = f"n/a ({type(exc).__name__})"
        print(
            f"  {w_p:.2f}   {v:.2f}   {c:.2f}  | {ra:.3f}   {rb:.3f}  |"
            f"   {gauss_balanced(min(rho, 1.0)):.4f}       {2 / c - 1:.4f}          | {sm}"
            f"          | ({ends[0]:.4f}, 0), (0, {ends[1]:.4f})"
        )

    print()
    print("check of the proved end point: (dual bound, best single atom) / (t / w_p) at tau = 0.9, 1, 1.1 times tau*")
    for w_p, v, c in ((0.2, 0.2, 1.5), (0.3, 0.3, 1.9), (0.1, 0.3, 1.5), (0.3, 0.1, 1.5), (0.01, 0.01, 1.05)):
        cells = "   ".join("%.5f, %.5f" % end_point_duality(w_p, v, c, k) for k in (0.9, 1.0, 1.1))
        print(f"  w_p={w_p:.2f} v={v:.2f} c={c:.2f}:  {cells}")

    print()
    print("D(a) hypercontractive at (c, c): smallest relative gap of the two-point inequality, quartic coefficient at x = 1")
    for a in (0.05, 0.2, 1.0 / 3.0, 0.45, 0.49):
        low, quartic = balanced_contact(a)
        print(f"  a={a:.3f} (c={1 / (1 - a):.3f}):  {low:+.1e}   {quartic:.4f}")

    if quick:
        return
    print()
    print("LP over all mixtures against the two-atom mixture {(0,0), D(a)} and L_Gauss(c-1)")
    G.in_hc_exact = C.hc_holds
    for w, c in ((0.2, 1.5), (0.05, 1.5), (0.3, 1.9), (0.1, 1.2)):
        inst = ov_instance(w, w, c)
        pts = G.build_marginal_grid(inst[0], inst[1], inst[3])
        law = disjoint_law(c)
        for theta in (0.1, 0.3, 0.5, 0.7, 0.9):
            _, lp_val, _ = G.dd_worker((*inst, theta, pts))
            print(
                f"  w={w:.2f} c={c:.2f} theta={theta:.1f}:  LP {lp_val:.5f}   D(a) {C.v_ind(*law, theta):.5f}"
                f"   Gauss {gauss_v(c - 1.0, theta):.5f}"
            )


if __name__ == "__main__":
    main()
