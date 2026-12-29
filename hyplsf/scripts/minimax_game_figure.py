"""Numbers for Figure `fig:minimax-game` (`figures/pdp/minimax_game.tex`).

The figure illustrates the three layers of formula (1) of `dnns.tex`,

    theta*rho_q + (1-theta)*(1+rho_u)
        >=  sup_W  min_w  inf_T  (D(T||P_w) - theta*D(T_Q||P_w,Q)) / D(T_U||P_w,U),

on the set-similarity instance of Theorem `thm:gapss-strict-separation`(iii):
(w_q, w_u, w_1, w_2) = (1/4, 1/2, 1/4, 3/16) and theta = 3/5.  The adversary
chooses a split W = {(pi_w, P_w)} of the coordinates into hidden components
(valid if the marginals are w_u, w_q, the average overlap is at least w_1 and
the average overlap of the independent products is at most w_2); the algorithm
answers with a component w and a tilted law T << P_w.

Three splits are compared.  Laws are triples (P[U=1], P[Q=1], P[U=Q=1]).

    no split          one component, the close law itself
    careless split    a sparse half and a dense half; the sparse half is easy
    best split        all-zero and all-one coordinates around one mixed law

For the best split the value agrees with 10/13 = 2/5 + 24/65 to seven digits.
The theorem proves that no split has a larger value, so this split is optimal up
to that precision.  (The comparison is numerical: Lemma `lem:taylor-hc` gives
only that the mixed law has value at most 10/13, its correlation being 1/sqrt 5.)

The inner infimum is computed here directly from the relative entropies, and
compared with `gapss_condensed.v_ind`, which gets the same number from two-point
hypercontractivity (an independent computation).

Usage (from the `scripts/` directory):
    python minimax_game_figure.py            # the numbers
    python minimax_game_figure.py --tikz     # coordinates of the curve in the figure
"""

from __future__ import annotations

import argparse
import math
from fractions import Fraction
from typing import List, Sequence, Tuple

import numpy as np
from scipy.optimize import minimize, minimize_scalar

import gapss_condensed as C

Law = Tuple[float, float, float]
Split = Sequence[Tuple[float, Law]]

INSTANCE = (0.25, 0.5, 0.25, 3.0 / 16.0)  # (w_q, w_u, w_1, w_2)
THETA = 0.6

ZEROS: Law = (0.0, 0.0, 0.0)
ONES: Law = (1.0, 1.0, 1.0)

NO_SPLIT: Split = [(1.0, (0.5, 0.25, 0.25))]
CARELESS_SPLIT: Split = [(0.5, (0.2, 0.1, 0.1)), (0.5, (0.8, 0.4, 0.4))]
BEST_SPLIT: Split = [
    (float(Fraction(11, 48)), ZEROS),
    (float(Fraction(65, 96)), (0.6, 3.0 / 13.0, 3.0 / 13.0)),
    (float(Fraction(3, 32)), ONES),
]
SPLITS = {"no split": NO_SPLIT, "careless split": CARELESS_SPLIT, "best split": BEST_SPLIT}

# The non-constant components, in the order of the bars of the figure.
CURVES = {
    "no split": NO_SPLIT[0][1],
    "sparse half": CARELESS_SPLIT[0][1],
    "dense half": CARELESS_SPLIT[1][1],
    "mixed": BEST_SPLIT[1][1],
}


def check_split(split: Split, instance=INSTANCE, tol: float = 1e-12) -> Tuple[float, float]:
    """Assert that the split is a valid adversary; return (close overlap, far overlap)."""
    wq, wu, w1, w2 = instance
    assert abs(sum(pi for pi, _ in split) - 1.0) < tol
    assert abs(sum(pi * p for pi, (p, _, _) in split) - wu) < tol
    assert abs(sum(pi * q for pi, (_, q, _) in split) - wq) < tol
    close = sum(pi * z for pi, (_, _, z) in split)
    far = sum(pi * p * q for pi, (p, q, _) in split)
    assert close >= w1 - tol and far <= w2 + tol
    return close, far


def is_constant(law: Law) -> bool:
    """Whether the data coordinate is constant, so that no tilt T << P moves T_U."""
    return law[0] in (0.0, 1.0)


def _kl_terms(t: Sequence[float], p: Sequence[float]) -> float:
    """Relative entropy sum t log(t/p), infinite if t is not dominated by p."""
    total = 0.0
    for a, b in zip(t, p):
        if a <= 0.0:
            continue
        if b <= 0.0:
            return math.inf
        total += a * math.log(a / b)
    return total


def cells(law: Law) -> Tuple[float, float, float, float]:
    """Probabilities of (u, q) = (1,1), (1,0), (0,1), (0,0)."""
    p, q, z = law
    return z, p - z, q - z, 1.0 - p - q + z


def ratio(law: Law, tilt: Law, theta: float = THETA) -> float:
    """The quotient of formula (1) for the tilted law `tilt` (same parametrization)."""
    p, q, _ = law
    tu, tq, _ = tilt
    d_joint = _kl_terms(cells(tilt), cells(law))
    d_u = _kl_terms((tu, 1.0 - tu), (p, 1.0 - p))
    d_q = _kl_terms((tq, 1.0 - tq), (q, 1.0 - q))
    if d_u <= 0.0:
        return math.inf
    return (d_joint - theta * d_q) / d_u


def _tilt(law: Law, tu: float, tq: float, frac: float) -> Law:
    """Tilt with marginals (tu, tq); `frac` places T(1,1) in its feasible interval.

    Cells that are empty under `law` stay empty, as T << P requires.
    """
    z, p10, p01, p00 = cells(law)
    lo, hi = max(0.0, tu + tq - 1.0), min(tu, tq)
    if p01 <= 0.0:   # Q = 1 implies U = 1
        return tu, tq, tq
    if p10 <= 0.0:   # U = 1 implies Q = 1
        return tu, tq, tu
    if p00 <= 0.0 or z <= 0.0:
        raise NotImplementedError("laws with other empty cells are not needed here")
    return tu, tq, lo + frac * (hi - lo)


def profile(law: Law, tu: float, theta: float = THETA) -> Tuple[float, Law]:
    """min over tilts T << P with T_U(1) = tu of the quotient, and the minimizer."""
    _, _, p01, _ = cells(law)
    eps = 1e-9
    best = (math.inf, law)
    if p01 <= 0.0:
        res = minimize_scalar(
            lambda tq: ratio(law, (tu, tq, tq), theta),
            bounds=(eps, tu - eps), method="bounded", options={"xatol": 1e-12},
        )
        return float(res.fun), (tu, float(res.x), float(res.x))
    for tq0 in (0.1, 0.3, 0.5, 0.7, 0.9):
        for f0 in (0.2, 0.5, 0.8):
            res = minimize(
                lambda x: ratio(law, _tilt(law, tu, x[0], x[1]), theta),
                x0=[tq0, f0], bounds=[(eps, 1 - eps), (eps, 1 - eps)], method="L-BFGS-B",
            )
            if res.fun < best[0]:
                best = (float(res.fun), _tilt(law, tu, res.x[0], res.x[1]))
    return best


def best_tilt(law: Law, theta: float = THETA) -> Tuple[float, Law]:
    """inf over T << P with T_U != P_U of the quotient, and a minimizing tilt.

    Constant components admit no such T, so the infimum is +infinity: they carry
    no information.  The infimum may be approached only as T -> P; the search
    therefore stays a little away from T_U = P_U.
    """
    if is_constant(law):
        return math.inf, law
    p = law[0]
    grid = [t for t in np.linspace(0.002, 0.998, 250) if abs(t - p) > 2e-3]
    vals = [profile(law, t, theta)[0] for t in grid]
    k = int(np.argmin(vals))
    lo, hi = grid[max(k - 1, 0)], grid[min(k + 1, len(grid) - 1)]
    res = minimize_scalar(lambda t: profile(law, t, theta)[0], bounds=(lo, hi), method="bounded",
                          options={"xatol": 1e-10})
    if res.fun < vals[k]:
        return float(res.fun), profile(law, float(res.x), theta)[1]
    return vals[k], profile(law, grid[k], theta)[1]


def split_value(split: Split, theta: float = THETA) -> Tuple[float, List[float]]:
    """min over the components of the best-filter value, and the list of those values."""
    vals = [best_tilt(law, theta)[0] for _, law in split]
    return min(vals), vals


def curve(law: Law, lo: float, hi: float, steps: int, theta: float = THETA) -> List[Tuple[float, float]]:
    """Points (T_U(1), min over the rest of T) of the profile, skipping T_U = P_U."""
    out = []
    for t in np.linspace(lo, hi, steps):
        if abs(t - law[0]) < 1e-3:
            continue
        out.append((float(t), profile(law, float(t), theta)[0]))
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--tikz", action="store_true", help="print the curve of the figure")
    args = parser.parse_args()

    print("instance (w_q, w_u, w_1, w_2) = %s, theta = %.2f" % (INSTANCE, THETA))
    print("upper bound of thm:gapss-strict-separation: 2/5 + 24/65 = 10/13 = %.5f\n" % (10 / 13))
    for name, split in SPLITS.items():
        close, far = check_split(split)
        value, vals = split_value(split)
        print("%s: close overlap %.4f, far overlap %.4f, value %.4f" % (name, close, far, value))
        for (pi, law), val in zip(split, vals):
            if is_constant(law):
                print("   pi = %.4f  constant %s: no tilt, +inf" % (pi, "ones" if law[0] else "zeros"))
                continue
            _, tilt = best_tilt(law)
            hc = C.v_ind(law[0], law[1], law[2], THETA) + 1.0 - THETA
            print("   pi = %.4f  law (%.4f, %.4f, %.4f): inf_T = %.5f at T = (%.4f, %.4f, %.4f)"
                  " | from hypercontractivity %.5f" % (pi, *law, val, *tilt, hc))
    if args.tikz:
        print("\n% curves (T_U(1), min over the rest of T) and their lowest points")
        for name, law in CURVES.items():
            pts = curve(law, 0.03, 0.97, 48)
            val, tilt = best_tilt(law)
            print("%% %s: lowest point (%.4f, %.4f)" % (name, tilt[0], val))
            print(" ".join("(%.3f,%.4f)" % pt for pt in pts))


if __name__ == "__main__":
    main()
