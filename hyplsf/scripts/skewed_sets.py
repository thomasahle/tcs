"""Set similarity search on skewed data: the hidden-label formula against earlier bounds.

McCauley, Mikkelsen and Pagh (PODS 2018, arXiv:1804.03054) study random sets in
which element i is present independently with probability p_i, and a query q
that is alpha-correlated with one data point x: q_i = x_i with probability
alpha, and q_i is a fresh Bernoulli(p_i) otherwise.  Their Theorem 1 has query
time n^(rho + eps) and space n^(1 + rho + eps), where

    sum_i p_i^(1 + rho) / phat_i = sum_i p_i,      phat_i = (1 - alpha) p_i + alpha.

With finitely many frequencies this is a hidden-label instance of Section 5 of
`dnns.tex`, the frequency being the label.  On elements of frequency p the
planted pair has the law

    P_p = (P[U=1], P[Q=1], P[U=Q=1]) = (p, p, p * phat),

and far sets are independent of the query.  The region of the instance is the
closed convex hull of the single-law regions L({P_p}); its balanced exponent is
max over theta of the min over p of V_theta^ind(P_p).

This script compares, for frequency classes given as (number of elements,
frequency):

    Chosen Path on the expected similarities (the baseline of their Figure 1),
    their Theorem 1,
    their Theorem 1 on the best single class, which is log(phat) / log(p),
    Supermajorities on each class, i.e. the balanced exponent of L({P_p}),
    the hidden-label formula.

The regions L({P_p}) come from two-point hypercontractivity
(`gapss_condensed.v_ind`), so the last two columns are numerical.  They assume
constant frequencies: for p -> 0 the alphabet is no longer fixed, and there
Supermajorities and Chosen Path agree on a single class.

Usage (from the `scripts/` directory):
    python skewed_sets.py
"""

from __future__ import annotations

import math
from typing import List, Sequence, Tuple

import gapss_condensed as C

Law = Tuple[float, float, float]
Classes = Sequence[Tuple[float, float]]  # (number of elements, frequency)

THETA_LO, THETA_HI = 0.02, 0.98


def p_hat(p: float, alpha: float) -> float:
    """P[q_i = 1 | x_i = 1] for an alpha-correlated query."""
    return (1.0 - alpha) * p + alpha


def planted_law(p: float, alpha: float) -> Law:
    """Law (P[U=1], P[Q=1], P[U=Q=1]) of the planted pair on elements of frequency p."""
    return p, p, p * p_hat(p, alpha)


def mmp_exponent(classes: Classes, alpha: float) -> float:
    """rho of their Theorem 1: sum_i p_i^(1+rho) / phat_i = sum_i p_i (0 < p_i < 1)."""
    mass = sum(m * p for m, p in classes)

    def excess(rho: float) -> float:
        return sum(m * p ** (1.0 + rho) / p_hat(p, alpha) for m, p in classes) - mass

    lo, hi = 0.0, 1.0  # excess(0) > 0 > excess(1), and excess is decreasing
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        lo, hi = (mid, hi) if excess(mid) > 0.0 else (lo, mid)
    return 0.5 * (lo + hi)


def chosen_path_exponent(classes: Classes, alpha: float) -> float:
    """log(b_1) / log(b_2) for the expected Braun-Blanquet similarities b_1 and b_2."""
    mass = sum(m * p for m, p in classes)
    b1 = sum(m * p * p_hat(p, alpha) for m, p in classes) / mass
    b2 = sum(m * p * p for m, p in classes) / mass
    return math.log(b1) / math.log(b2)


def single_class_exponent(p: float, alpha: float) -> float:
    """Their Theorem 1 when every element has frequency p."""
    return math.log(p_hat(p, alpha)) / math.log(p)


def supermajority_exponent(p: float, alpha: float) -> float:
    """Balanced exponent of L({P_p}): Supermajorities on elements of frequency p."""
    law = planted_law(p, alpha)
    return C.maximize(lambda th: C.v_ind(*law, th), THETA_LO, THETA_HI)[0]


def hidden_label_exponent(frequencies: Sequence[float], alpha: float) -> float:
    """Balanced exponent of the convex hull of the regions L({P_p}).

    It does not depend on how many elements each frequency has, as long as there
    are enough of each to sample from.
    """
    laws = [planted_law(p, alpha) for p in frequencies]
    return C.maximize(
        lambda th: min(C.v_ind(*law, th) for law in laws), THETA_LO, THETA_HI
    )[0]


def rows(alpha: float, ps: Sequence[float], ratio: float = 8.0) -> List[Tuple[float, ...]]:
    """Their Figure 1: half of the elements with frequency p, half with p / ratio."""
    out = []
    for p in ps:
        classes = [(1.0, p), (1.0, p / ratio)]
        out.append((
            p,
            chosen_path_exponent(classes, alpha),
            mmp_exponent(classes, alpha),
            min(single_class_exponent(q, alpha) for _, q in classes),
            supermajority_exponent(p, alpha),
            supermajority_exponent(p / ratio, alpha),
            hidden_label_exponent([q for _, q in classes], alpha),
        ))
    return out


def main() -> None:
    alpha = 2.0 / 3.0
    print("alpha = 2/3; half of the elements have frequency p and half p/8 (their Figure 1)")
    print("   p   | Chosen Path | Theorem 1 | Theorem 1, best class | Supermaj. p, p/8  | hidden-label formula")
    for row in rows(alpha, (0.05, 0.1, 0.2, 0.3, 0.4, 0.5)):
        print("  %.2f |   %.4f    |  %.4f   |        %.4f         |  %.4f  %.4f   |   %.4f" % row)
    print()
    print("one frequency p: Theorem 1 (= Chosen Path) against Supermajorities")
    for p in (0.001, 0.01, 0.05, 0.1, 0.25, 0.5):
        print("  p = %.3f:  %.4f  %.4f" % (p, single_class_exponent(p, alpha), supermajority_exponent(p, alpha)))


if __name__ == "__main__":
    main()
