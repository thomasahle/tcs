"""A hidden-label instance where a filter on two labels beats either label alone.

Section 5 of `dnns.tex` defines, for a hidden-label mixture W = {(pi_w, P_w)},
the region C_W = closed conv of the union of the single-law regions L({P_w}).
For one law the region L({P}) is convex, so mixing filters never helps there.
Across labels with *different* laws the union need not be convex, and a filter
that samples coordinates from two labels (and asks a point to pass on both) can
reach exponent pairs that neither label reaches.

Examples: the two labels of Figure `fig:hidden-label` (`figures/pdp/hidden_label.tex`,
each label alone 0.312, both 0.298, which is what `newparts/datadep.tex` quotes),
and instances where half of the coordinates follow a 2x2 law A and the other half
its transpose.  With V_P(theta) = min of theta*rho_q + (1-theta)*rho_u over L({P}),

    balanced exponent of L({P})          = max_theta V_P(theta),
    balanced exponent of conv(L(A), L(B)) = max_theta min(V_A(theta), V_B(theta)).

For every fixed theta the hull is as good as the better label and no better;
the gain at the balanced point comes from the two labels being good at
different ends of the trade-off.

All numbers are numerical: V_P is computed by `gapss_condensed.v_ind` from
two-point hypercontractivity tested on a grid of functions.

Usage (from `scripts/`):
    python two_label_example.py
"""

from __future__ import annotations

from typing import Tuple

import gapss_condensed as C

Law = Tuple[float, float, float]

THETA_LO, THETA_HI = 0.02, 0.98

# The two labels of Figure fig:hidden-label, as (P[U=1], P[Q=1], P[U=Q=1]).
FIGURE_LABEL_1: Law = (0.08, 0.28, 0.08)
FIGURE_LABEL_2: Law = (0.72, 0.92, 0.72)


def transpose(law: Law) -> Law:
    """Swap the roles of data and query in a law (P[U=1], P[Q=1], P[U=Q=1])."""
    p, q, z = law
    return q, p, z


def balanced(law: Law) -> float:
    """Balanced exponent of the single-law region L({law})."""
    return C.maximize(lambda th: C.v_ind(*law, th), THETA_LO, THETA_HI)[0]


def balanced_two_labels(law_a: Law, law_b: Law) -> float:
    """Balanced exponent of the convex hull of L({law_a}) and L({law_b})."""
    return C.maximize(
        lambda th: min(C.v_ind(*law_a, th), C.v_ind(*law_b, th)), THETA_LO, THETA_HI
    )[0]


def end_points(law: Law) -> Tuple[float, float]:
    """(rho_q at rho_u = 0, rho_u at rho_q = 0) of L({law}), from small and large theta."""
    lin = max(C.v_ind(*law, th) / th for th in (0.004, 0.01, 0.02))
    fast = max(C.v_ind(*law, th) / (1.0 - th) for th in (0.98, 0.99, 0.996))
    return lin, fast


def main() -> None:
    print("Figure fig:hidden-label: label 1 alone %.4f, label 2 alone %.4f, both labels %.4f"
          % (balanced(FIGURE_LABEL_1), balanced(FIGURE_LABEL_2),
             balanced_two_labels(FIGURE_LABEL_1, FIGURE_LABEL_2)))
    print("   near-linear-space rho_q: label 1 %.3f, label 2 %.3f | rho_u at rho_q = 0: label 1 %.3f, label 2 %.3f"
          % (end_points(FIGURE_LABEL_1)[0], end_points(FIGURE_LABEL_2)[0],
             end_points(FIGURE_LABEL_1)[1], end_points(FIGURE_LABEL_2)[1]))
    print()
    print("law A = (P[U=1], P[Q=1], P[U=Q=1]); the other label carries its transpose")
    print("   A                  | balanced: A alone, transpose alone, both labels"
          " | rho_q at rho_u=0: A, transpose | rho_u at rho_q=0: A, transpose")
    for law in ((0.05, 0.5, 0.05), (0.1, 0.5, 0.1), (0.1, 0.4, 0.08), (0.2, 0.6, 0.2), (0.3, 0.3, 0.2)):
        other = transpose(law)
        la, fa = end_points(law)
        lb, fb = end_points(other)
        print("  %-18s |   %.4f   %.4f   %.4f                      |   %.4f  %.4f            |   %.3f  %.3f"
              % (law, balanced(law), balanced(other), balanced_two_labels(law, other), la, lb, fa, fb))


if __name__ == "__main__":
    main()
