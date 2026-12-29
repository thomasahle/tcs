"""The condensed instance of set similarity search (GapSS), and a Jaccard sweep.

For GapSS(w_q, w_u, w_1, w_2) with w_2 >= w_q * w_u, the hidden-label adversary of
Proposition `prop:dd-halfspace` in `dnns.tex` may put weight pi = w_q*w_u/w_2 on
the 2x2 law P0 with

    P0_U(1) = w_2/w_q,   P0_Q(1) = w_2/w_u,   P0(1,1) = w_1*w_2/(w_q*w_u),

and weight 1 - pi on the point mass at (0, 0).  This mixture has the right
marginals, overlap w_1, and independent overlap exactly w_2.  Hence the
data-dependent region A_DD is contained in the independent-far region L({P0}).

More generally the adversary may also put weight pi1 on the point mass at (1, 1)
(`family_law`).  Every member of this one-parameter family has the same
correlation (w_1 - w_2) / sqrt((w_q - w_2) * (w_u - w_2)); the members differ in
how biased the two bits are.  For equal set sizes the member with unbiased bits
exists exactly when w_2 / w >= 1/2, and its region is the Gaussian one, which is
what ALRW achieves.

This script computes the regions L({P}) of the family from two-point
hypercontractivity and compares the balanced exponent with the linear program of
`compute_gapss_frontier.py` and with earlier algorithms.

Status of the numbers.  Every member of the family is a valid adversary, so the
family value is a lower bound on the DNNS exponent for every instance.  It is
the DNNS exponent only if no other mixture is better.  That is not proved here:
`--lp` compares with the linear program (over a grid of marginals) at a few
angles, where the two agree to four or five digits.

Usage (from the `scripts/` directory):
    python gapss_condensed.py            # benchmarks and Jaccard sweep
    python gapss_condensed.py --lp       # also compare with the linear program
"""

from __future__ import annotations

import argparse
import math
from typing import Callable, Tuple

import numpy as np

import compute_gapss_frontier as G

# Test functions f = (1, x) on the data bit, x = exp(LOG_X); x = 1 is constant.
LOG_X = np.concatenate([np.linspace(-16.0, 16.0, 1601), [-1e-3, 1e-3]])
GOLDEN = (math.sqrt(5.0) - 1.0) / 2.0


def condensed_law(
    wq: float, wu: float, w1: float, w2: float
) -> Tuple[float, float, float]:
    """Return (P0_U(1), P0_Q(1), P0(1,1)) of the condensed law."""
    assert wq * wu <= w2 <= w1 <= min(wq, wu)
    return w2 / wq, w2 / wu, w1 * w2 / (wq * wu)


def family_law(
    wq: float, wu: float, w1: float, w2: float, pi1: float
) -> Tuple[float, float, float, float]:
    """Interior law (P_U(1), P_Q(1), P(1,1)) and its weight, given weight pi1 on (1,1).

    The remaining weight 1 - pi1 - pi sits on (0, 0).  pi1 = 0 is the condensed law.
    """
    p, q = (w2 - pi1) / (wq - pi1), (w2 - pi1) / (wu - pi1)
    pi = (wq - pi1) * (wu - pi1) / (w2 - pi1)
    return p, q, (w1 - pi1) / pi, pi


def hc_holds(p: float, q: float, z: float, r_prime: float, s: float) -> bool:
    """Whether ||T f||_{r'} <= ||f||_s for all tested f, T f(b) = E[f(U) | Q=b].

    p, q are the data and query marginals and z = P(1, 1).  Tests the exact
    second-order condition, both indicators and f = (1, x) on a fine grid, so a
    `False` is rigorous up to rounding and a `True` is numerical.
    """
    corr2 = (z - p * q) ** 2 / (p * (1.0 - p) * q * (1.0 - q))
    if corr2 > (s - 1.0) / (r_prime - 1.0) + 1e-12:
        return False
    p1 = z / q
    p0 = (p - z) / (1.0 - q)
    with np.errstate(divide="ignore"):
        lq = np.log(np.array([1.0 - q, q]))
        for cond, lnorm in (
            (np.array([p0, p1]), math.log(p) / s),
            (np.array([1.0 - p0, 1.0 - p1]), math.log(1.0 - p) / s),
        ):
            lhs = np.logaddexp.reduce(lq + r_prime * np.log(cond)) / r_prime
            if lhs > lnorm + 1e-12:
                return False
        # log(1 - c + c x), stably for large |log x|
        la0 = np.logaddexp(math.log1p(-p0), math.log(p0) + LOG_X) if p0 > 0 else 0.0
        la1 = np.logaddexp(math.log1p(-p1), math.log(p1) + LOG_X) if p1 < 1 else LOG_X
        lhs = np.logaddexp(lq[0] + r_prime * la0, lq[1] + r_prime * la1) / r_prime
        rhs = np.logaddexp(math.log1p(-p), math.log(p) + s * LOG_X) / s
    return bool(np.max(lhs - rhs) <= 1e-12)


def v_ind(p: float, q: float, z: float, theta: float) -> float:
    """sup V such that (1/theta, 1/(1 - theta + V)) lies in HC of the law."""
    lo, hi = 0.0, theta
    for _ in range(42):
        mid = 0.5 * (lo + hi)
        if hc_holds(p, q, z, 1.0 / (1.0 - theta), 1.0 / (1.0 - theta + mid)):
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def maximize(fun: Callable[[float], float], lo: float, hi: float) -> Tuple[float, float]:
    """Golden-section maximum of a concave function on [lo, hi]."""
    a, b = lo, hi
    c, d = b - GOLDEN * (b - a), a + GOLDEN * (b - a)
    fc, fd = fun(c), fun(d)
    for _ in range(34):
        if fc < fd:
            a, c, fc = c, d, fd
            d = a + GOLDEN * (b - a)
            fd = fun(d)
        else:
            b, d, fd = d, c, fc
            c = b - GOLDEN * (b - a)
            fc = fun(c)
    return (fc, c) if fc > fd else (fd, d)


def balanced_condensed(wq: float, wu: float, w1: float, w2: float) -> Tuple[float, float]:
    """Balanced exponent of L({P0}) and the theta that attains it."""
    p, q, z = condensed_law(wq, wu, w1, w2)
    return maximize(lambda t: v_ind(p, q, z, t), 1e-3, 1.0 - 1e-3)


def v_family(
    wq: float, wu: float, w1: float, w2: float, theta: float, steps: int = 40
) -> Tuple[float, float]:
    """max over the family of v_ind, and the maximizing pi1 / w2."""

    def value(frac: float) -> float:
        p, q, z, pi = family_law(wq, wu, w1, w2, frac * w2)
        if pi + frac * w2 > 1.0 + 1e-12 or not (0.0 < p < 1.0 and 0.0 < q < 1.0):
            return -1.0
        return v_ind(p, q, min(z, p, q), theta)

    fracs = [k / steps for k in range(steps)]
    vals = [value(f) for f in fracs]
    k = max(range(steps), key=vals.__getitem__)
    if 0 < k < steps - 1:
        val, frac = maximize(value, fracs[k - 1], fracs[k + 1])
        if val > vals[k]:
            return val, frac
    return vals[k], fracs[k]


def balanced_family(wq: float, wu: float, w1: float, w2: float) -> Tuple[float, float, float]:
    """Balanced exponent of the family, with the theta and pi1 / w2 that attain it."""
    thetas = [k / 16.0 for k in range(2, 15)]
    vals = [v_family(wq, wu, w1, w2, t, 20)[0] for t in thetas]
    k = max(range(len(thetas)), key=vals.__getitem__)
    _, theta = maximize(
        lambda t: v_family(wq, wu, w1, w2, t, 20)[0], thetas[max(k - 1, 0)], thetas[min(k + 1, len(thetas) - 1)]
    )
    val, frac = v_family(wq, wu, w1, w2, theta)
    return val, theta, frac


def balanced_alrw(wq: float, wu: float, w1: float, w2: float) -> float:
    """Balanced exponent of ALRW after the usual embedding into the sphere."""
    denom = math.sqrt(wq * (1.0 - wq) * wu * (1.0 - wu))
    alpha = (w1 - wq * wu) / denom
    beta = (w2 - wq * wu) / denom
    a_eff = (alpha - beta) / (1.0 - beta)
    return (1.0 - a_eff) / (1.0 + a_eff)


def balanced_supermajorities(wq: float, wu: float, w1: float, w2: float) -> float:
    """Balanced exponent of the convex hull of the Supermajorities region."""
    val, _ = maximize(
        lambda t: G.di_worker((wq, wu, w1, w2, t))[1], 0.02, 0.98
    )
    return val


def jaccard_instance(w: float, j1: float, j2: float) -> Tuple[float, float, float, float]:
    """Equal set sizes w*d and Jaccard thresholds j1 > j2."""
    return w, w, 2.0 * w * j1 / (1.0 + j1), 2.0 * w * j2 / (1.0 + j2)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--lp", action="store_true", help="compare with the linear program")
    parser.add_argument("--density", type=float, default=0.001)
    args = parser.parse_args()

    print("Benchmarks of Ahle and Knudsen (balanced exponents)")
    for name, inst in G.BENCHMARK_PANELS.items():
        cond, _ = balanced_condensed(*inst)
        fam, theta, frac = balanced_family(*inst)
        print(
            f"  {name}: family {fam:.4f} (theta {theta:.3f}, pi1/w2 {frac:.3f}), "
            f"condensed {cond:.4f}, ALRW {balanced_alrw(*inst):.4f}, "
            f"Supermajorities {balanced_supermajorities(*inst):.4f}"
        )

    w = args.density
    print(f"\nJaccard, equal set sizes, density w = {w}")
    print("   j1    j2   b2   MinHash  ChosenP  Supermaj   ALRW   family  pi1/w2  vs best prior")
    for j1, j2 in (
        (0.9, 0.5), (0.9, 0.3), (0.9, 0.1), (0.7, 0.3), (0.7, 0.2), (0.7, 0.1),
        (0.5, 0.25), (0.5, 0.1), (0.5, 0.02), (0.3, 0.1), (0.3, 0.02),
        (0.1, 0.02), (0.1, 0.002),
    ):
        inst = jaccard_instance(w, j1, j2)
        if inst[3] < w * w:
            continue
        b1, b2 = inst[2] / w, inst[3] / w
        minhash = math.log(j1) / math.log(j2)
        chosen = math.log(b1) / math.log(b2)
        sm = balanced_supermajorities(*inst)
        alrw = balanced_alrw(*inst)
        fam, _, frac = balanced_family(*inst)
        prior = min(minhash, chosen, sm, alrw)
        print(
            f"  {j1:4.2f} {j2:5.3f} {b2:5.3f} {minhash:7.4f}  {chosen:7.4f}  {sm:8.4f} "
            f"{alrw:6.4f}  {fam:7.4f}  {frac:6.3f}  {100.0 * (fam / prior - 1.0):+6.1f}%"
        )

    if args.lp:
        G.in_hc_exact = hc_holds  # same arguments; many more test functions
        print("\nLinear program (grid adversary, fine tests) against the family")
        for name, inst in (
            ("sparse benchmark", G.BENCHMARK_PANELS["panel_a"]),
            ("subset benchmark", G.BENCHMARK_PANELS["panel_b"]),
            ("Jaccard (0.5, 0.1)", jaccard_instance(w, 0.5, 0.1)),
            ("Jaccard (0.9, 0.5)", jaccard_instance(w, 0.9, 0.5)),
        ):
            p0, q0, _ = condensed_law(*inst)
            pts = G.build_marginal_grid(inst[0], inst[1], inst[3], 12)
            pts = sorted(set(pts + [
                min(1.0, v * m) for v in (p0, q0) for m in (0.6, 0.8, 0.92, 1.08, 1.25, 1.6)
            ]))
            print(f"  {name}, {len(pts)} marginals")
            for theta in (0.2, 0.45, 0.6, 0.85):
                _, lp_val, atoms = G.dd_worker((*inst, theta, pts))
                fam, frac = v_family(*inst, theta)
                shown = sorted((round(a[0], 5), round(a[1][0], 3), round(a[1][1], 3)) for a in atoms or ())
                print(
                    f"    theta {theta:.2f}: LP {lp_val:.5f}, family {fam:.5f} "
                    f"(pi1/w2 {frac:.3f}); LP atoms (weight, p, q): {shown}"
                )


if __name__ == "__main__":
    main()
