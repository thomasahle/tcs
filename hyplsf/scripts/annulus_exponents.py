"""Annulus queries: the data-dependent DNNS exponent against published exponents.

Problem.  Close pairs have similarity in [a_lo, a_hi]; far pairs have similarity
at most b_lo or at least b_hi, where b_lo < a_lo <= a_hi < b_hi.  Similarity is
the correlation <u, q> on the sphere, or 1 - 2 * (Hamming distance / d).

DNNS.  A mixture in the hidden-label region of `dnns.tex` has its mixture of
products on one side or the other, so the region is the intersection of two
one-sided regions.  The correlation-floor argument (Proposition
`prop:correlation-floor`, applied to q and to -q) gives the Gaussian region
L_Gauss(kappa) with

    kappa = min((a_lo - b_lo) / (1 - |b_lo|), (b_hi - a_hi) / (1 - |b_hi|)),

balanced exponent (1 - kappa) / (1 + kappa), and exponent 0 if kappa >= 1.  For
binary Hamming space with b_lo, b_hi >= 0 two-atom mixtures show this is tight.
On the sphere the paper proves this only in its correlation model.

Baselines.
  * Sphere: Aumuller, Christiani, Pagh, Silvestri, "Distance-sensitive hashing"
    (arXiv:1703.07867v2), Theorem 6.4.  It needs
        t(a_lo) * t(a_hi) = t(b_lo) * t(b_hi),   t(x) = (1 - x) / (1 + x),
    and gives rho = (c_a + 1/c_a) / (c_b + 1/c_b), c_x = sqrt(t(x_lo) / t(x_hi)).
  * Hamming: bit sampling combined with anti bit sampling (their Theorem 6.1
    with collision probability (1 - t)^a * t^b), optimized over a, b >= 0.

Point-to-hyperplane search is the symmetric case a_lo = -a1, a_hi = a1,
b_lo = -a2, b_hi = a2: the close point makes |<u, q>| <= a1 with the normal q
of the query hyperplane and every other point makes |<u, q>| >= a2.  Then
kappa = (a2 - a1) / (1 - a2).  Published exponents, with d = (angle - pi/2)^2
the squared angular distance to the hyperplane:
  * H-Hash and EH-Hash, Jain, Vijayanarasimhan, Grauman (NIPS 2010), Claims 3.2
    and 3.3: collision probabilities 1/4 - d/pi^2 and acos(sin^2(sqrt(d)))/pi.
  * BH-Hash, Liu, Wang, Mu, Kumar, Chang (ICML 2012), Theorem 1: 1/2 - 2d/pi^2.
  * ACPS Section 6.1 / Theorem 6.4: (1 - a2^2) / (1 + a2^2) for a1 = 0.
All four are data-independent.

Usage:
    python scripts/annulus_exponents.py
"""

from __future__ import annotations

import math
from typing import Optional


def dnns_balanced(a_lo: float, a_hi: float, b_lo: float, b_hi: float) -> float:
    """Balanced data-dependent exponent for the annulus problem."""
    kappa = min((a_lo - b_lo) / (1.0 - abs(b_lo)), (b_hi - a_hi) / (1.0 - abs(b_hi)))
    return max(0.0, (1.0 - kappa) / (1.0 + kappa))


def acps_matching_b_hi(a_lo: float, a_hi: float, b_lo: float) -> float:
    """The b_hi that satisfies the balance condition of Theorem 6.4."""
    t = lambda x: (1.0 - x) / (1.0 + x)
    target = t(a_lo) * t(a_hi) / t(b_lo)
    return (1.0 - target) / (1.0 + target)


def acps_sphere(a_lo: float, a_hi: float, b_lo: float, b_hi: float) -> float:
    """Exponent of Theorem 6.4 (the balance condition must hold)."""
    t = lambda x: (1.0 - x) / (1.0 + x)
    assert abs(t(a_lo) * t(a_hi) - t(b_lo) * t(b_hi)) < 1e-9
    c_a = math.sqrt(t(a_lo) / t(a_hi))
    c_b = math.sqrt(t(b_lo) / t(b_hi))
    return (c_a + 1.0 / c_a) / (c_b + 1.0 / c_b)


def bit_sampling_annulus(r: float, s_lo: float, s_hi: float) -> Optional[float]:
    """Best exponent of (1 - t)^a * t^b: minimize the exponent at distance r,
    subject to collision probability at most 1/n at distances s_lo and s_hi."""
    big = lambda t: math.log(1.0 / (1.0 - t))
    small = lambda t: math.log(1.0 / t)
    det = big(s_lo) * small(s_hi) - big(s_hi) * small(s_lo)
    a = (small(s_hi) - small(s_lo)) / det
    b = (big(s_lo) - big(s_hi)) / det
    if a < 0.0 or b < 0.0:
        return None
    return a * big(r) + b * small(r)


def hyperplane_published(a1: float, a2: float) -> dict:
    """Published exponents log p1 / log p2 for point-to-hyperplane search."""
    d1, d2 = math.asin(a1) ** 2, math.asin(a2) ** 2
    families = {
        "H-Hash": lambda d: 0.25 - d / math.pi ** 2,
        "EH-Hash": lambda d: math.acos(math.sin(math.sqrt(d)) ** 2) / math.pi,
        "BH-Hash": lambda d: 0.5 - 2.0 * d / math.pi ** 2,
    }
    out = {name: math.log(prob(d1)) / math.log(prob(d2)) for name, prob in families.items()}
    out["ACPS"] = acps_sphere(-a1, a1, -a2, a2)
    return out


def hyperplane_dnns(a1: float, a2: float) -> tuple:
    """(kappa, balanced exponent, near-linear-space query exponent)."""
    kappa = (a2 - a1) / (1.0 - a2)
    if kappa >= 1.0:
        return kappa, 0.0, 0.0
    return kappa, (1.0 - kappa) / (1.0 + kappa), 1.0 - kappa ** 2


def main() -> None:
    print("Sphere, close similarity exactly a (Theorem 6.4 of ACPS fixes b_hi)")
    print("     a   b_lo   b_hi    ACPS    DNNS   near-neighbour search alone (a, b_lo)")
    for a, b_lo in ((0.5, 0.3), (0.5, 0.1), (0.7, 0.5), (0.3, 0.1), (0.0, -0.3), (0.0, -0.45)):
        b_hi = acps_matching_b_hi(a, a, b_lo)
        k_lo = (a - b_lo) / (1.0 - abs(b_lo))  # the near-neighbour problem alone
        nns = (1.0 - k_lo) / (1.0 + k_lo)
        print(
            f"  {a:4.2f}  {b_lo:5.2f}  {b_hi:5.3f}  {acps_sphere(a, a, b_lo, b_hi):6.3f}  "
            f"{dnns_balanced(a, a, b_lo, b_hi):6.3f}  {nns:6.3f}"
        )

    print("\nHamming, distance r, far points within r/c or beyond c*r")
    print("     r     c   bit sampling   DNNS   1/(2c-1)")
    for r, c in ((0.2, 1.5), (0.1, 2.0), (0.15, 1.2), (0.25, 1.8), (0.05, 3.0)):
        s_lo, s_hi = r / c, c * r
        base = bit_sampling_annulus(r, s_lo, s_hi)
        ours = dnns_balanced(1 - 2 * r, 1 - 2 * r, 1 - 2 * s_hi, 1 - 2 * s_lo)
        shown = "    none" if base is None else f"{base:8.3f}"
        print(f"  {r:4.2f}  {c:4.2f}      {shown}  {ours:6.3f}    {1 / (2 * c - 1):6.3f}")

    print("\nPoint-to-hyperplane search on the sphere: close |<u,q>| <= a1, far |<u,q>| >= a2")
    print("    a1    a2   H-Hash  EH-Hash  BH-Hash   ACPS  |  DNNS balanced   near-linear space")
    for a1, a2 in ((0.0, 0.1), (0.0, 0.2), (0.0, 0.3), (0.0, 0.4), (0.0, 0.5), (0.05, 0.2), (0.1, 0.3), (0.1, 0.5)):
        pub = hyperplane_published(a1, a2)
        _, bal, lin = hyperplane_dnns(a1, a2)
        print(
            f"  {a1:4.2f}  {a2:4.2f}   {pub['H-Hash']:.3f}    {pub['EH-Hash']:.3f}    {pub['BH-Hash']:.3f}   "
            f"{pub['ACPS']:.3f}  |     {bal:.3f}           {lin:.3f}"
        )


if __name__ == "__main__":
    main()
