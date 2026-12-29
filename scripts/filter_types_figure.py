"""Coordinates for figures/pdp/filter_types.tex.

The figure shows one filter of a Case 2 node of the peeling tree (Theorem
thm:kl-peeling) in the simplex of types over a three-letter alphabet.  This
script computes every curve, line and dot of the right-hand panel, prints them
in TikZ syntax, and checks that the figure file contains exactly these numbers:

    python scripts/filter_types_figure.py

Needs numpy.  All relative entropies are in nats.
"""
import math
import pathlib

import numpy as np

FIGURE = pathlib.Path(__file__).resolve().parent.parent / "figures/pdp/filter_types.tex"

# Corners of the triangle (in cm) for the letters a, b, c.
CORNERS = np.array([[0.0, 0.0], [4.6, 0.0], [2.3, 4.6 * math.sqrt(3) / 2]])
CENTRE = np.array([5, 4, 5]) / 14  # bucket centre: a distribution on {a, b, c}
LEVEL = 0.15                       # the filter threshold d_u
SAMPLE = 14                        # number of sampled coordinates, l
DRAWS = 60                         # number of data points shown
SEED = 23
TANGENT_ANGLES = (20, 140, 250)    # directions (degrees) of the three tests drawn


def to_xy(t):
    """Map a distribution t (shape (3,)) to a point of the triangle (shape (2,))."""
    return np.asarray(t) @ CORNERS


def kl(t):
    """D(t || CENTRE) for a distribution t of shape (3,)."""
    return sum(ti * math.log(ti / wi) for ti, wi in zip(t, CENTRE) if ti > 0)


def boundary_point(angle, level):
    """The distribution with D(t || CENTRE) = level in direction `angle` (radians).

    The direction is measured in the plane of the triangle, from the centre.
    """
    system = np.vstack([CORNERS.T, np.ones(3)])
    step = np.linalg.solve(system, np.array([math.cos(angle), math.sin(angle), 0.0]))
    hi = min(-wi / di for wi, di in zip(CENTRE, step) if di < 0) * (1 - 1e-12)
    lo = 0.0
    assert kl(CENTRE + hi * step) > level
    for _ in range(80):
        mid = (lo + hi) / 2
        if kl(CENTRE + mid * step) > level:
            hi = mid
        else:
            lo = mid
    return CENTRE + (lo + hi) / 2 * step


def contour(level, points):
    """Points (in cm) of the curve {t : D(t || CENTRE) = level}."""
    return [to_xy(boundary_point(2 * math.pi * i / points, level)) for i in range(points)]


def tangent_test(degrees):
    """The likelihood-ratio test that touches the level set in the given direction.

    For a point t* of the level set, the test accepts t if E_t[log(t*/CENTRE)] >= LEVEL.
    Since D(t || CENTRE) >= E_t[log(t*/CENTRE)], everything it accepts lies outside
    the relative-entropy ball, and its boundary touches the ball at t*.  Returns the
    two points where the boundary meets the triangle, and an arrow on the accepting side.
    """
    touch = boundary_point(math.radians(degrees), LEVEL)
    score = np.log(touch / CENTRE)
    excess = score - LEVEL  # value of the test statistic at the three corners, minus LEVEL
    ends = []
    for i, j in ((0, 1), (1, 2), (2, 0)):
        if (excess[i] > 0) != (excess[j] > 0):
            s = excess[i] / (excess[i] - excess[j])
            ends.append(CORNERS[i] + s * (CORNERS[j] - CORNERS[i]))
    outward = to_xy(touch) - to_xy(CENTRE)
    outward /= np.linalg.norm(outward)
    arrow = (to_xy(touch) + 0.06 * outward, to_xy(touch) + 0.36 * outward)
    return ends, arrow


def sample_types():
    """Types of DRAWS points on SAMPLE coordinates drawn from CENTRE, with multiplicities.

    Returns two lists of (xy, multiplicity): types inside the ball, and stored types.
    """
    rng = np.random.default_rng(SEED)
    counts = {}
    for c in rng.multinomial(SAMPLE, CENTRE, size=DRAWS):
        counts[tuple(c)] = counts.get(tuple(c), 0) + 1
    inside, stored = [], []
    for c, m in counts.items():
        t = np.array(c) / SAMPLE
        (stored if kl(t) >= LEVEL else inside).append((to_xy(t), m))
    return inside, stored


def stored_probability():
    """Exact probability that a draw from CENTRE has D(type || CENTRE) >= LEVEL."""
    total = 0.0
    for a in range(SAMPLE + 1):
        for b in range(SAMPLE + 1 - a):
            c = SAMPLE - a - b
            if kl((a / SAMPLE, b / SAMPLE, c / SAMPLE)) >= LEVEL:
                ways = math.factorial(SAMPLE) // (
                    math.factorial(a) * math.factorial(b) * math.factorial(c))
                total += ways * CENTRE[0]**a * CENTRE[1]**b * CENTRE[2]**c
    return total


def point(p):
    """A point in TikZ syntax, in cm with three decimals."""
    return "(%.3f,%.3f)" % tuple(p)


def dot(p, multiplicity):
    """A dot as x/y/multiplicity, the format of the figure's \\foreach lists."""
    return "%.3f/%.3f/%d" % (p[0], p[1], multiplicity)


def main():
    pieces = []  # every string that must occur in the figure file

    outer = [point(p) for p in contour(LEVEL, 72)]
    inner = [point(p) for p in contour(LEVEL / 4, 36)]
    print("outer curve:", " ".join(outer))
    print("inner curve:", " ".join(inner))
    pieces += outer + inner

    print("centre:", point(to_xy(CENTRE)))
    pieces.append(point(to_xy(CENTRE)))
    for degrees in TANGENT_ANGLES:
        ends, arrow = tangent_test(degrees)
        line = " -- ".join(point(p) for p in ends)
        tip = " -- ".join(point(p) for p in arrow)
        print("test at %d degrees: %s   arrow: %s" % (degrees, line, tip))
        pieces += [point(p) for p in ends] + [tip]

    inside, stored = sample_types()
    print("inside:", ", ".join(dot(p, m) for p, m in inside))
    print("stored:", ", ".join(dot(p, m) for p, m in stored))
    pieces += [dot(p, m) for p, m in inside + stored]
    n_stored = sum(m for _, m in stored)
    print("%d of %d points are stored; exact probability %.3f, exp(-l d) = %.3f"
          % (n_stored, DRAWS, stored_probability(), math.exp(-SAMPLE * LEVEL)))
    assert n_stored == 7 and abs(stored_probability() - 0.121) < 5e-4

    if FIGURE.exists():
        text = "".join(FIGURE.read_text().split())
        # a line of the figure may list its end points in either order
        missing = [p for p in pieces if "".join(p.split()) not in text]
        assert not missing, missing
        print("%s contains all %d computed coordinates" % (FIGURE.name, len(pieces)))


if __name__ == "__main__":
    main()
