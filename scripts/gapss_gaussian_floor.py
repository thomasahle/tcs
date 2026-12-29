"""A rigorous Gaussian floor for set similarity search (GapSS), and where it wins.

Claim.  For GapSS(w_q, w_u, w_1, w_2) with w_2 < w_1 <= min(w_q, w_u), every valid
hidden-label mixture {(pi, p, q, z)} (data marginal p, query marginal q, overlap z)
has an atom with correlation at least

    rho_floor = (w_1 - w_2) / sqrt((w_q - w_2) * (w_u - w_2)).

Proof sketch.  Put m = sum pi*p*q <= w_2.  Then sum pi*(z - p*q) >= w_1 - m, and by
Cauchy-Schwarz

    sum pi*sqrt(p(1-p)q(1-q)) = sum pi*sqrt(p(1-q) * q(1-p))
                             <= sqrt((w_u - m) * (w_q - m)).

So some atom has correlation at least (w_1 - m) / sqrt((w_u - m)(w_q - m)), which is
decreasing in m because w_1 <= min(w_q, w_u).  With Lemma `lem:taylor-hc` of
`dnns.tex` this gives L_Gauss(rho_floor) inside A_DD, hence the balanced exponent
(1 - rho_floor) / (1 + rho_floor).

The ALRW embedding has effective correlation
    (w_1 - w_2) / (sqrt(w_q(1-w_q) w_u(1-w_u)) - (w_2 - w_q w_u)),
and sqrt((A - t)(B - t)) <= sqrt(A B) - t for A = w_u(1-w_q), B = w_q(1-w_u),
t = w_2 - w_q w_u >= 0, with equality iff A = B or t = 0.  So the floor beats ALRW
exactly when the set sizes differ (and far sets are correlated).

This script checks the mixture claim on random mixtures and tabulates the floor
against earlier algorithms.

Usage (from `scripts/`):
    python gapss_gaussian_floor.py
"""

from __future__ import annotations

import math
import random
from typing import Tuple

import compute_gapss_frontier as G
import gapss_condensed as C


def floor_correlation(wq: float, wu: float, w1: float, w2: float) -> float:
    return (w1 - w2) / math.sqrt((wq - w2) * (wu - w2))


def alrw_correlation(wq: float, wu: float, w1: float, w2: float) -> float:
    return (w1 - w2) / (math.sqrt(wq * (1 - wq) * wu * (1 - wu)) - (w2 - wq * wu))


def balanced(kappa: float) -> float:
    return (1.0 - kappa) / (1.0 + kappa)


def linear_space(kappa: float) -> float:
    """Query exponent of L_Gauss(kappa) at near-linear space."""
    return 1.0 - kappa * kappa


def check_random_mixtures(trials: int = 20000, seed: int = 1) -> Tuple[int, float]:
    """Random mixtures: is the best atom correlation at least the floor of the
    instance the mixture itself defines?  Returns (#mixtures, smallest margin)."""
    rng = random.Random(seed)
    worst, count = float("inf"), 0
    for _ in range(trials):
        k = rng.randint(1, 5)
        weights = [rng.random() for _ in range(k)]
        total = sum(weights)
        atoms = []
        for wgt in weights:
            p, q = rng.random(), rng.random()
            z = rng.uniform(max(0.0, p + q - 1.0), min(p, q))
            atoms.append((wgt / total, p, q, z))
        wu = sum(a * p for a, p, _, _ in atoms)
        wq = sum(a * q for a, _, q, _ in atoms)
        w1 = sum(a * z for a, _, _, z in atoms)
        w2 = sum(a * p * q for a, p, q, _ in atoms)
        if not w2 < w1 <= min(wq, wu):
            continue
        best = max((z - p * q) / math.sqrt(p * (1 - p) * q * (1 - q)) for _, p, q, z in atoms)
        worst = min(worst, best - floor_correlation(wq, wu, w1, w2))
        count += 1
    return count, worst


def row(name: str, inst: Tuple[float, float, float, float]) -> str:
    wq, wu, w1, w2 = inst
    k_floor, k_alrw = floor_correlation(*inst), alrw_correlation(*inst)
    sm = C.balanced_supermajorities(*inst)
    big = max(wq, wu)
    chosen = math.log(w1 / big) / math.log(w2 / big)
    j1, j2 = w1 / (wq + wu - w1), w2 / (wq + wu - w2)
    minhash = math.log(j1) / math.log(j2)
    prior = min(sm, chosen, minhash, balanced(k_alrw))
    return (
        f"  {name:<28} {minhash:7.4f} {chosen:7.4f} {sm:7.4f} {balanced(k_alrw):7.4f} "
        f"{balanced(k_floor):7.4f}  {100 * (balanced(k_floor) / prior - 1):+6.1f}%"
    )


def main() -> None:
    count, worst = check_random_mixtures()
    print(f"random mixtures: {count} tested, smallest (best atom correlation - floor) = {worst:.2e}")
    head = "  instance                     MinHash ChosenP Supermj    ALRW   floor  vs best prior"
    print("\nBenchmarks of Ahle and Knudsen (balanced exponents; the floor is proved)")
    print(head)
    print(row("sparse (.001,.0009,.0008,.0002)", G.BENCHMARK_PANELS["panel_a"]))
    print(row("subset (.1,.2,.1,.05)", G.BENCHMARK_PANELS["panel_b"]))
    print("\nSubset search: the query is contained in the planted set (w_1 = w_q)")
    print(head)
    for wq, wu, frac in (
        (0.1, 0.2, 0.5), (0.05, 0.2, 0.5), (0.02, 0.2, 0.5), (0.1, 0.4, 0.6), (0.05, 0.4, 0.7),
        (0.01, 0.1, 0.3), (0.001, 0.01, 0.3), (0.001, 0.004, 0.5), (0.25, 0.5, 0.75),
    ):
        inst = (wq, wu, wq, frac * wq)   # far sets contain at most `frac` of the query
        if inst[3] <= wq * wu:
            continue
        print(row(f"wq={wq:g} wu={wu:g} far {frac:g}", inst))
    print("\nJaccard with unequal set sizes (sparse, w_q = 0.001)")
    print(head)
    for j1, j2, ratio in ((0.5, 0.1, 1.0), (0.5, 0.1, 1.5), (0.5, 0.1, 2.0), (0.3, 0.1, 2.0), (0.3, 0.1, 3.0), (0.2, 0.05, 4.0)):
        wq = 0.001
        wu = ratio * wq
        inst = (wq, wu, j1 * (wq + wu) / (1 + j1), j2 * (wq + wu) / (1 + j2))
        print(row(f"J=({j1:g},{j2:g}) |u|/|q|={ratio:g}", inst))


if __name__ == "__main__":
    main()
