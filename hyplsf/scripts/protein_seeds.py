"""Protein seed search as a DNNS problem: optimal exponents for BLOSUM62.

A substitution matrix is a table of log-likelihood ratios,
    s(a, b) = (1/lambda) * log(q(a, b) / (p(a) p(b))),
between the joint law q of aligned residues in related proteins and the product
of the background frequencies p (Karlin and Altschul).  Finding a related
sequence among unrelated ones is therefore DNNS with close law q and an
independent far law, the setting of Section 3 of `dnns.tex`.  Its score filters
are threshold tests on sums of s(a, b)-like scores, which is what BLAST's
"neighbourhood words" are.

This script reconstructs q from the BLOSUM62 scores and the Robinson-Robinson
background frequencies, and compares exponents (query time n^rho_q, space
n^(1 + rho_u), n = number of unrelated candidate positions):

  * exact k-mer seeds: rho = log(sum_a q(a,a)) / log(sum_a p(a)^2);
  * exact seeds of adaptive length (Dubiner's bucketing forest; also the
    equal-frequency case of McCauley, Mikkelsen and Pagh): sum_a q(a,a) p(a)^(-rho) = 1.
    A trie stops where n * prod p(a_i) = 1, the expected number of unrelated
    data positions under the query's leaf, so the weight is the marginal p(a),
    not the pair probability p(a)^2.  (Until 2026-12-28 this script used
    p(a)^2 here, which halved the adaptive exponents; for a uniform alphabet
    the adaptive and the fixed-length exponent must agree, and now do.);
  * the same over a reduced alphabet (residues merged into groups);
  * the best decision tree of ForestDSH (Gholami Davoodi et al., arXiv:1905.04559,
    Definition 4), which allows any pairing of data and query symbols at a node.
    It contains the exact seeds over the same alphabet, but not the trees over a
    reduced alphabet (a merged symbol costs it one bucket per member);
  * the best embedding into the sphere followed by spherical filters:
    (1 - kappa) / (1 + kappa), kappa the maximal correlation of q;
  * score filters (Theorem `thm:score-upper`), optimized numerically with
    `practical_pdp_solver.py`; the reported pairs are certified achievable.

Caveat on the asymptotics.  The balanced optimum for BLOSUM62 is, to within 1%,
the optimum of the two-letter reduction "tryptophan or not" (0.1736, a random
GapSS instance, so Supermajorities is optimal for it): W has frequency 0.0125
and likelihood ratio 37.  In the limit of long alignments the best filter
therefore looks at the rare conserved residue only, and needs windows of
hundreds of positions.  The exponents say what is possible asymptotically; they
are not a statement about seeds of the length used in practice.

Check of the input: the scale lambda and relative entropy H computed below should
match the published values for ungapped BLOSUM62, lambda = 0.3176 and H = 0.4012 nats.

Usage (from `scripts/`):
    python protein_seeds.py
"""

from __future__ import annotations

import math
from typing import Dict, List, Sequence, Tuple

import numpy as np

from scipy.optimize import brentq, minimize

from practical_pdp_solver import PracticalPDPSolver, SolverOptions

RESIDUES = "ARNDCQEGHILKMFPSTWYV"
BLOSUM62 = [
    [4, -1, -2, -2, 0, -1, -1, 0, -2, -1, -1, -1, -1, -2, -1, 1, 0, -3, -2, 0],
    [-1, 5, 0, -2, -3, 1, 0, -2, 0, -3, -2, 2, -1, -3, -2, -1, -1, -3, -2, -3],
    [-2, 0, 6, 1, -3, 0, 0, 0, 1, -3, -3, 0, -2, -3, -2, 1, 0, -4, -2, -3],
    [-2, -2, 1, 6, -3, 0, 2, -1, -1, -3, -4, -1, -3, -3, -1, 0, -1, -4, -3, -3],
    [0, -3, -3, -3, 9, -3, -4, -3, -3, -1, -1, -3, -1, -2, -3, -1, -1, -2, -2, -1],
    [-1, 1, 0, 0, -3, 5, 2, -2, 0, -3, -2, 1, 0, -3, -1, 0, -1, -2, -1, -2],
    [-1, 0, 0, 2, -4, 2, 5, -2, 0, -3, -3, 1, -2, -3, -1, 0, -1, -3, -2, -2],
    [0, -2, 0, -1, -3, -2, -2, 6, -2, -4, -4, -2, -3, -3, -2, 0, -2, -2, -3, -3],
    [-2, 0, 1, -1, -3, 0, 0, -2, 8, -3, -3, -1, -2, -1, -2, -1, -2, -2, 2, -3],
    [-1, -3, -3, -3, -1, -3, -3, -4, -3, 4, 2, -3, 1, 0, -3, -2, -1, -3, -1, 3],
    [-1, -2, -3, -4, -1, -2, -3, -4, -3, 2, 4, -2, 2, 0, -3, -2, -1, -2, -1, 1],
    [-1, 2, 0, -1, -3, 1, 1, -2, -1, -3, -2, 5, -1, -3, -1, 0, -1, -3, -2, -2],
    [-1, -1, -2, -3, -1, 0, -2, -3, -2, 1, 2, -1, 5, 0, -2, -1, -1, -1, -1, 1],
    [-2, -3, -3, -3, -2, -3, -3, -3, -1, 0, 0, -3, 0, 6, -4, -2, -2, 1, 3, -1],
    [-1, -2, -2, -1, -3, -1, -1, -2, -2, -3, -3, -1, -2, -4, 7, -1, -1, -4, -3, -2],
    [1, -1, 1, 0, -1, 0, 0, 0, -1, -2, -2, 0, -1, -2, -1, 4, 1, -3, -2, -2],
    [0, -1, 0, -1, -1, -1, -1, -2, -2, -1, -1, -1, -1, -2, -1, 1, 5, -2, -2, 0],
    [-3, -3, -4, -4, -2, -2, -3, -2, -2, -3, -2, -3, -1, 1, -4, -3, -2, 11, 2, -3],
    [-2, -2, -2, -3, -2, -1, -2, -3, 2, -1, -1, -2, -1, 3, -3, -2, -2, 2, 7, -1],
    [0, -3, -3, -3, -1, -2, -2, -3, -3, 3, 1, -2, 1, -1, -2, -2, 0, -3, -1, 4],
]
# Robinson and Robinson (1991) background frequencies, in the order of RESIDUES.
BACKGROUND = [
    0.07805, 0.05129, 0.04487, 0.05364, 0.01925, 0.04264, 0.06295, 0.07377, 0.02199, 0.05142,
    0.09019, 0.05744, 0.02243, 0.03856, 0.05203, 0.07120, 0.05841, 0.01330, 0.03216, 0.06441,
]
REDUCED_ALPHABETS: Dict[str, str] = {
    "Murphy 10 letters": "LVIM C A G ST P FYW EDNQ KR H",
    "DIAMOND 11 letters": "KREDQN C G H ILV M F Y W P STA",
    "hydrophobic/polar, 2 letters": "AVLIMCFWYG RNDQEHKPST",
    "W or not, 2 letters": "W ARNDCQEGHILKMFPSTYV",
}


def target_frequencies() -> Tuple[np.ndarray, float]:
    """Joint law q(a, b) = p(a) p(b) exp(lambda s(a, b)), with lambda solving sum q = 1."""
    s = np.array(BLOSUM62, dtype=float)
    assert np.array_equal(s, s.T)
    p = np.array(BACKGROUND)
    p = p / p.sum()
    lo, hi = 1e-3, 2.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if (np.outer(p, p) * np.exp(mid * s)).sum() < 1.0:
            lo = mid
        else:
            hi = mid
    lam = 0.5 * (lo + hi)
    return np.outer(p, p) * np.exp(lam * s), lam


def solve_exponent(pairs: Sequence[Tuple[float, float]]) -> float:
    """rho with sum_i match_i * far_i^(-rho) = 1 over the matching classes."""
    lo, hi = 0.0, 1.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if sum(m * f ** (-mid) for m, f in pairs) < 1.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def exact_seed_exponents(q: np.ndarray, groups: Sequence[Sequence[int]]) -> Tuple[float, float]:
    """(fixed length, adaptive length) exponents for exact matching of group labels."""
    pu, pq = q.sum(axis=1), q.sum(axis=0)
    match = [q[np.ix_(g, g)].sum() for g in groups]
    far = [pu[g].sum() * pq[g].sum() for g in groups]
    fixed = math.log(sum(match)) / math.log(sum(far))
    # adaptive: a leaf is where n * (product of the data marginals) reaches 1
    adaptive = solve_exponent([(m, pu[g].sum()) for m, g in zip(match, groups)])
    return fixed, adaptive


def forest_dsh_exponent(q: np.ndarray, delta: float = 1.0) -> float:
    """lambda* - 1 of ForestDSH for the joint law q and M = N^delta queries.

    Definition 4 of arXiv:1905.04559: lambda* is the maximum of
    (max(1, delta) + mu + nu delta) / (1 + mu + nu - eta) over min(mu, nu) >= eta >= 0
    with sum_ij q_ij^(1 + mu + nu - eta) a_i^(-mu) b_j^(-nu) = 1, a and b the marginals.
    Their Theorem 2: no decision tree has total complexity below N^lambda*.  For
    delta = 1 this is the balanced exponent 1 + rho.  Check: their Example 1,
    q = [[0.4, 0.3], [0.1, 0.2]], has lambda* = 1.7203 (this routine: 1.7205).
    """
    a, b = q.sum(axis=1), q.sum(axis=0)
    mask = q > 0
    lq = np.log(q[mask])
    la = np.log(np.repeat(a[:, None], q.shape[1], axis=1)[mask])
    lb = np.log(np.repeat(b[None, :], q.shape[0], axis=0)[mask])

    def eta_of(mu: float, nu: float):
        g = lambda eta: np.log(np.sum(np.exp((1 + mu + nu - eta) * lq - mu * la - nu * lb)))
        hi = min(mu, nu)
        if hi <= 0 or g(0.0) > 0 or g(hi) < 0:
            return None
        return brentq(g, 0.0, hi, xtol=1e-14)

    def lam(x) -> float:
        mu, nu = math.exp(x[0]), math.exp(x[1])
        eta = eta_of(mu, nu)
        if eta is None:
            return -1.0
        return (max(1.0, delta) + mu + nu * delta) / (1 + mu + nu - eta)

    grid = np.log(np.geomspace(0.02, 80, 50))
    start = max(((lam((x0, x1)), x0, x1) for x0 in grid for x1 in grid))
    res = minimize(lambda x: -lam(x), start[1:], method="Nelder-Mead",
                   options={"xatol": 1e-10, "fatol": 1e-13, "maxiter": 4000})
    return max(start[0], -res.fun) - max(1.0, delta)


def maximal_correlation(q: np.ndarray) -> float:
    pu, pq = q.sum(axis=1), q.sum(axis=0)
    return float(np.linalg.svd(q / np.sqrt(np.outer(pu, pq)), compute_uv=False)[1])


def score_filter_frontier(q: np.ndarray, weights: Sequence[float]) -> List[Tuple[float, float]]:
    """Certified achievable (rho_q, rho_u) pairs of score filters, one per weight."""
    far = np.outer(q.sum(axis=1), q.sum(axis=0))
    points = []
    for w in weights:
        res = PracticalPDPSolver(
            [q], [far], options=SolverOptions(weight_q=w, weight_u=1.0 - w, max_outer=60, restarts=3)
        ).solve()
        if res["certified"]:
            points.append((float(res["certified_rho_q"]), float(res["certified_rho_u"])))
    return points


def balanced_from_points(points: Sequence[Tuple[float, float]]) -> float:
    """Diagonal point of the convex hull of achievable pairs (mixtures are achievable)."""
    best = min(max(a, b) for a, b in points)
    for a1, b1 in points:
        for a2, b2 in points:
            if (a1 - b1) * (a2 - b2) < 0:  # on opposite sides of the diagonal
                t = (b1 - a1) / ((a2 - b2) + (b1 - a1))
                best = min(best, a1 + t * (a2 - a1))
    return best


def main() -> None:
    q, lam = target_frequencies()
    pu = q.sum(axis=1)
    entropy = float((q * np.log(q / np.outer(BACKGROUND, BACKGROUND))).sum())
    print(f"lambda = {lam:.4f} (published 0.3176), H = {entropy:.4f} nats (published 0.4012)")
    print(f"identity of related pairs: {np.trace(q):.3f}; of unrelated pairs: {(pu * pu).sum():.3f}")
    print(f"largest deviation of the marginals of q from the background: {np.abs(pu - BACKGROUND).max():.4f}")

    index = {r: i for i, r in enumerate(RESIDUES)}
    singles = [[i] for i in range(20)]
    fixed, adaptive = exact_seed_exponents(q, singles)
    kappa = maximal_correlation(q)
    print("\nbalanced exponents (rho_q = rho_u)")
    print(f"  exact k-mer seeds, fixed length          {fixed:.4f}")
    print(f"  exact seeds, adaptive length             {adaptive:.4f}")
    for name, spec in REDUCED_ALPHABETS.items():
        groups = [[index[r] for r in grp] for grp in spec.split()]
        assert sorted(i for g in groups for i in g) == list(range(20))
        f, a = exact_seed_exponents(q, groups)
        print(f"  {name:<28} fixed {f:.4f}, adaptive {a:.4f}")
    print(f"  ForestDSH, best decision tree            {forest_dsh_exponent(q):.4f}")
    w = index["W"]
    rest = [i for i in range(20) if i != w]
    two = np.array([[q[w, w], q[w, rest].sum()], [q[rest, w].sum(), q[np.ix_(rest, rest)].sum()]])
    print(f"  ForestDSH on 'W or not'                  {forest_dsh_exponent(two):.4f}")
    try:
        from gapss_condensed import balanced_supermajorities
        opt = balanced_supermajorities(two[:, 0].sum(), two[0].sum(), two[0, 0], two[:, 0].sum() * two[0].sum())
        print(f"  optimum on 'W or not' (Supermajorities)  {opt:.4f}")
    except ImportError:
        pass
    print(f"  best embedding + spherical filters       {(1 - kappa) / (1 + kappa):.4f}  (maximal correlation {kappa:.4f})")

    weights = [0.02, 0.1, 0.25, 0.4, 0.5, 0.6, 0.75, 0.9, 0.98]
    points = score_filter_frontier(q, weights)
    print(f"  score filters (certified achievable)     {balanced_from_points(points):.4f}")
    print("\nscore filters, certified pairs (rho_q, rho_u):")
    for w, (a, b) in zip(weights, points):
        print(f"  weight on rho_q {w:4.2f}:  rho_q = {a:.4f}, rho_u = {b:.4f}")
    print(f"\nspherical filters at near-linear space: rho_q = {1 - kappa * kappa:.4f}")


if __name__ == "__main__":
    main()
