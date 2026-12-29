"""Aggregates of O(1) distances cost nothing: max-products, Frechet, Hausdorff.

Setting.  A data point is a k-tuple of binary vectors, u = (x_1, ..., x_k) with
x_i in {0,1}^d, written as one string over the alphabet {0,1}^k; a query is a
k-tuple (y_1, ..., y_k).  The joint type of (u, q) determines the k x k matrix of
cross Hamming distances d_ij = dist(x_i, y_j) / d.  Let

    D(u, q) = N((d_ij)_ij)

for a function N that is monotone and positively homogeneous: a maximum over
matched pairs (l_infinity-product), a sum (l_1-product), a minimum over
traversals of a maximum (discrete Frechet distance), a maximum of minima
(Hausdorff distance), an order statistic, ...  Close: D <= r.  Far: D >= c r.
None of these is of the form sum_t cost(u_t, q_t), except the plain sum.

Claim.  L_Gauss(1 - 1/c) is contained in A_DD, so the balanced exponent is at
most 1 / (2c - 1), the exponent of a single Hamming cube, for every c > 1.  It is
also at least that whenever one factor can be isolated (all vertices equal).

Proof.  Take a valid hidden-label mixture {(pi_w, P_w)}: its close law has
cross distances d with N(d) <= r, its far-product law has cross distances d~
with N(d~) >= c r.
  (1) Pigeonhole.  Some pair (i, j) has d~_ij >= c d_ij (and d~_ij > 0).
      Otherwise d~ <= lambda c d entrywise for some lambda < 1, and then
      N(d~) <= lambda c N(d) < c r.
  (2) Floor for that pair.  With X = (-1)^(U_i), Y = (-1)^(Q_j), means mu and
      standard deviations sigma inside atom w:  sum pi Cov_w(X, Y) =
      2 (d~_ij - d_ij), and sum pi sigma_X sigma_Y <= 1 - |1 - 2 d~_ij| by
      Cauchy-Schwarz and AM-GM.  So some atom has a pair of observables with
      correlation at least 2 (d~_ij - d_ij) / (1 - |1 - 2 d~_ij|) >= 1 - 1/c.
  (3) Lemma `lem:taylor-hc` of `dnns.tex`: such an atom has
      L_Gauss(1 - 1/c) inside L(P_w).  Intersect over the mixtures.
The far set is a union (one piece per pair that may carry the gap), which is why
the argument needs no convexity: every valid mixture is valid for one piece.

Special case, conjunctions.  For two DNNS problems A and B on alphabets that are
put side by side, with close = (A-close and B-close) and far = (A-far or B-far),
A_DD(A and B) = A_DD(A) intersected with A_DD(B).  "Contains": a mixture that is
valid for the conjunction is valid for A or for B after forgetting the other
part, and forgetting a part only removes filters.  "Is contained in": extend a
mixture for A by point masses on the B-part, which carry no information.

Euclidean factors.  In the correlation model of `thm:exact-gaussian-dd` (every
vertex a centred observable of unit variance, d_ij^2 = 2 - 2 E[U_i Q_j]) the same
steps give an atom with correlation at least 1 - 1/c^2, hence L_Gauss(1 - 1/c^2)
and the balanced exponent 1 / (2 c^2 - 1) of a single sphere.

Data-independent hashing cannot do this.  For a hash family on the max-product
of k cubes, the collision probability of a pair whose parts are tau_1, ...,
tau_k noisy (part l has correlation exp(-tau_l)) is a positive combination of
exp(-sum_l tau_l |S_l|), hence log-convex in (tau_1, ..., tau_k) and equal to 1
at the origin (O'Donnell, Wu and Zhou's argument, with k noise rates).  The
close point (tau_r, ..., tau_r) is the average of the k points k tau_r e_l, and
on each axis log-convexity compares k tau_r with tau_cr, the far point that
agrees with the query on all parts but one.  So every locality-sensitive family
has rho >= min(1, k tau_r / tau_cr), tau_x = -log(1 - 2x): about k / c for
small r, and no family at all for c <= about k.  `lsh_lower_bound` returns the
bound and `and_of_bit_sampling` the best AND-composition, which is close to it.

This script
  * checks steps (1) and (2) on random mixtures for several aggregates N, in the
    Hamming model and in the correlation model, and
  * compares, for the max-product of two Hamming cubes, the data-independent
    score filters of Section 3 (local optimizer of `practical_pdp_solver.py`,
    so an upper bound on the data-independent optimum) with 1 / (2c - 1).

Usage (from `scripts/`):
    python aggregate_products.py            # checks only, a few seconds
    python aggregate_products.py --filters  # also the filter comparison, about a minute
"""

from __future__ import annotations

import itertools
import sys
from typing import Callable, Dict, List, Sequence, Tuple

import numpy as np


def frechet(d: np.ndarray) -> float:
    """Discrete Frechet distance from the k x k matrix of cross distances."""
    k = d.shape[0]
    best = np.full((k, k), np.inf)
    for i in range(k):
        for j in range(k):
            if i == 0 and j == 0:
                prev = 0.0
            else:
                prev = min(
                    best[i - 1, j] if i > 0 else np.inf,
                    best[i, j - 1] if j > 0 else np.inf,
                    best[i - 1, j - 1] if i > 0 and j > 0 else np.inf,
                )
            best[i, j] = max(prev, d[i, j])
    return float(best[k - 1, k - 1])


def hausdorff(d: np.ndarray) -> float:
    """Hausdorff distance between the two vertex sets."""
    return float(max(d.min(axis=1).max(), d.min(axis=0).max()))


AGGREGATES: Dict[str, Callable[[np.ndarray], float]] = {
    "max over matched pairs": lambda d: float(np.diag(d).max()),
    "sum over matched pairs": lambda d: float(np.diag(d).sum()),
    "min over matched pairs": lambda d: float(np.diag(d).min()),
    "discrete Frechet": frechet,
    "Hausdorff": hausdorff,
    "geometric mean of matched pairs": lambda d: float(np.exp(np.log(np.maximum(np.diag(d), 1e-300)).mean())),
}


def cross_distances(law: np.ndarray, k: int) -> np.ndarray:
    """d_ij = P(U_i != Q_j) for a law on ({0,1}^k)^2 given as a (2^k, 2^k) array."""
    symbols = list(itertools.product((0, 1), repeat=k))
    d = np.zeros((k, k))
    for a, u in enumerate(symbols):
        for b, q in enumerate(symbols):
            for i in range(k):
                for j in range(k):
                    if u[i] != q[j]:
                        d[i, j] += law[a, b]
    return d


def best_pair_correlation(atom: np.ndarray, k: int) -> np.ndarray:
    """Correlation of (-1)^(U_i) and (-1)^(Q_j) inside an atom, as a k x k matrix (0 if degenerate)."""
    symbols = np.array(list(itertools.product((0, 1), repeat=k)))
    signs = 1.0 - 2.0 * symbols                      # (2^k, k)
    pu, pq = atom.sum(axis=1), atom.sum(axis=0)
    mu_u, mu_q = pu @ signs, pq @ signs              # means of the k observables
    exy = signs.T @ atom @ signs                     # E[X_i Y_j]
    cov = exy - np.outer(mu_u, mu_q)
    sd = np.sqrt(np.outer(np.maximum(1.0 - mu_u**2, 0.0), np.maximum(1.0 - mu_q**2, 0.0)))
    with np.errstate(divide="ignore", invalid="ignore"):
        return np.where(sd > 1e-12, cov / sd, 0.0)


def check_random_mixtures(k: int = 2, trials: int = 4000, seed: int = 0) -> Dict[str, Tuple[int, float]]:
    """For random mixtures, compare the best atom correlation with 1 - 1/c.

    Each random mixture is valid for the instance (r, c) with r = N(d) and
    c = N(d~) / N(d).  Returns, per aggregate, (number of mixtures with c > 1,
    smallest value of best correlation - (1 - 1/c)); the claim is that the
    latter is >= 0.
    """
    rng = np.random.default_rng(seed)
    size = 2**k
    out = {name: [0, np.inf] for name in AGGREGATES}
    for _ in range(trials):
        atoms = int(rng.integers(1, 5))
        pi = rng.dirichlet(np.ones(atoms))
        laws = []
        for _ in range(atoms):
            # concentrated atoms, so that clustered (large c) mixtures occur often
            base = rng.dirichlet(np.full(size * size, rng.choice([0.05, 0.3, 1.0]))).reshape(size, size)
            laws.append(base)
        close = sum(p * law for p, law in zip(pi, laws))
        far = sum(p * np.outer(law.sum(axis=1), law.sum(axis=0)) for p, law in zip(pi, laws))
        d, d_far = cross_distances(close, k), cross_distances(far, k)
        best = max(best_pair_correlation(law, k).max() for law in laws)
        for name, agg in AGGREGATES.items():
            r, far_value = agg(d), agg(d_far)
            if r <= 1e-9 or far_value <= r * (1 + 1e-9):
                continue
            c = far_value / r
            out[name][0] += 1
            out[name][1] = min(out[name][1], best - (1.0 - 1.0 / c))
    return {name: (int(n), float(gap)) for name, (n, gap) in out.items()}


def check_random_mixtures_euclidean(k: int = 2, trials: int = 3000, seed: int = 0) -> Dict[str, Tuple[int, float]]:
    """Correlation-model version of `check_random_mixtures`.

    An atom is a random law on R^(2k) with a few support points (the first k
    coordinates are the data vertices, the last k the query vertices).  The
    coordinates are standardised under the mixture, so that the close law lies in
    the model of `thm:exact-gaussian-dd`; d_ij = sqrt(2 - 2 E[U_i Q_j]) under the
    mixture and under the mixture of products.  Returns, per aggregate, (number
    of mixtures with c > 1, smallest value of best atom correlation - (1 - 1/c^2)).
    """
    rng = np.random.default_rng(seed)
    out = {name: [0, np.inf] for name in AGGREGATES}
    for _ in range(trials):
        atoms = int(rng.integers(1, 5))
        pi = rng.dirichlet(np.ones(atoms))
        shared = rng.normal(size=(8, 2 * k)) @ rng.normal(size=(2 * k, 2 * k))   # common correlated component
        spread = rng.choice([0.2, 1.0, 3.0])                                   # how far apart the atoms sit
        points, weights = [], []
        for _ in range(atoms):
            m = int(rng.integers(3, 9))
            pts = shared[rng.integers(0, 8, size=m)] * rng.choice([0.0, 1.0]) + rng.normal(size=(m, 2 * k))
            pts = pts + spread * rng.normal(size=2 * k)
            points.append(pts)
            weights.append(rng.dirichlet(np.ones(m)))
        mean = sum(p * (w @ x) for p, w, x in zip(pi, weights, points))
        second = sum(p * (w @ (x - mean) ** 2) for p, w, x in zip(pi, weights, points))
        points = [(x - mean) / np.sqrt(second) for x in points]
        close = sum(p * np.einsum("m,mi,mj->ij", w, x[:, :k], x[:, k:]) for p, w, x in zip(pi, weights, points))
        far = sum(p * np.outer(w @ x[:, :k], w @ x[:, k:]) for p, w, x in zip(pi, weights, points))
        d = np.sqrt(np.maximum(2 - 2 * close, 0.0))
        d_far = np.sqrt(np.maximum(2 - 2 * far, 0.0))
        best = -1.0
        for w, x in zip(weights, points):
            mu = w @ x
            cov = np.einsum("m,mi,mj->ij", w, x[:, :k] - mu[:k], x[:, k:] - mu[k:])
            var = w @ (x - mu) ** 2
            best = max(best, float((cov / np.sqrt(np.outer(var[:k], var[k:]))).max()))
        for name, agg in AGGREGATES.items():
            r, far_value = agg(d), agg(d_far)
            if r <= 1e-9 or far_value <= r * (1 + 1e-9):
                continue
            c = far_value / r
            out[name][0] += 1
            out[name][1] = min(out[name][1], best - (1.0 - 1.0 / c**2))
    return {name: (int(n), float(gap)) for name, (n, gap) in out.items()}


def lsh_lower_bound(r: float, c: float, k: int = 2) -> float:
    """Lower bound on rho = log p1 / log p2 of any LSH family for the max-product of k cubes.

    Relative distances r < c r < 1/2.  Uses only log-convexity of the collision
    probability in the noise rates; see the module docstring.
    """
    tau_r, tau_cr = -np.log(1 - 2 * r), -np.log(1 - 2 * c * r)
    return float(min(1.0, k * tau_r / tau_cr))


def and_of_bit_sampling(r: float, c: float, k: int = 2, max_bits: int = 60) -> float:
    """Best rho of an AND of bit samplings with the same number of bits on each of the k parts.

    With m bits per part the close pair collides with probability (1 - r)^(k m)
    and the worst far pair (one part at c r, the others identical) with
    (1 - c r)^m, so rho = k log(1 - r) / log(1 - c r) for every m; capped at 1.
    """
    rho = k * np.log(1 - r) / np.log(1 - c * r)
    return float(min(1.0, rho))


def bsc(kappa: float) -> np.ndarray:
    return np.array([[1 + kappa, 1 - kappa], [1 - kappa, 1 + kappa]]) / 4.0


def product_law(law_a: np.ndarray, law_b: np.ndarray) -> np.ndarray:
    """Law on ({0,1}^2)^2 with independent parts, index ((u_A, u_B), (q_A, q_B))."""
    return np.einsum("ac,bd->abcd", law_a, law_b).reshape(4, 4)


def data_independent_comparison(cases: Sequence[Tuple[float, float]]) -> List[Tuple[float, float, float, float, float]]:
    """(r, c, single factor, max-product, 1/(2c-1)) with data-independent score filters."""
    import protein_seeds as seeds
    from practical_pdp_solver import PracticalPDPSolver, SolverOptions

    def balanced(close, far) -> float:
        pts = []
        for w in (0.3, 0.4, 0.45, 0.5, 0.55, 0.6, 0.7):
            res = PracticalPDPSolver(
                close, far, options=SolverOptions(weight_q=w, weight_u=1 - w, max_outer=80, restarts=4)
            ).solve()
            if res["certified"]:
                pts.append((float(res["certified_rho_q"]), float(res["certified_rho_u"])))
        return seeds.balanced_from_points(pts) if pts else float("nan")

    rows = []
    for r, c in cases:
        k1, k2 = 1 - 2 * r, 1 - 2 * c * r
        single = balanced([bsc(k1)], [bsc(k2)])
        far = []
        for s in (0.0, r / 2, r, (1 + c) * r / 2, c * r, 0.5):    # distance of the other part
            far += [product_law(bsc(k2), bsc(1 - 2 * s)), product_law(bsc(1 - 2 * s), bsc(k2))]
        both = balanced([product_law(bsc(k1), bsc(k1))], far)
        rows.append((r, c, single, both, 1.0 / (2 * c - 1)))
    return rows


def main() -> None:
    print("random mixtures: best atom correlation minus (1 - 1/c); the claim is that it is never negative")
    for k in (2, 3):
        res = check_random_mixtures(k=k, trials=4000 if k == 2 else 1500, seed=k)
        for name, (n, gap) in res.items():
            print(f"  k={k}  {name:<32} {n:5d} mixtures with c > 1, smallest margin {gap:+.4f}")
    print("correlation model (Euclidean factors): best atom correlation minus (1 - 1/c^2)")
    for k in (2, 3):
        for name, (n, gap) in check_random_mixtures_euclidean(k=k, trials=3000, seed=10 + k).items():
            print(f"  k={k}  {name:<32} {n:5d} mixtures with c > 1, smallest margin {gap:+.4f}")
    print()
    print("max-product of k cubes: any LSH family | AND of bit sampling | data-dependent 1/(2c-1)")
    for r, c, k in ((0.1, 2.0, 2), (0.05, 3.0, 2), (0.2, 1.5, 2), (0.02, 4.0, 2), (0.02, 4.0, 3), (0.01, 6.0, 4)):
        print(f"  r={r:.2f} c={c:.1f} k={k}:  >= {lsh_lower_bound(r, c, k):.4f} | {and_of_bit_sampling(r, c, k):.4f} | {1 / (2 * c - 1):.4f}")
    if "--filters" in sys.argv:
        print()
        print("max-product of two Hamming cubes, balanced exponents")
        print("     r    c | one cube, data-independent | product, data-independent | data-dependent, both")
        for r, c, single, both, dd in data_independent_comparison(((0.1, 2.0), (0.1, 1.5), (0.05, 3.0), (0.2, 1.5))):
            print(f"  {r:.2f}  {c:.1f} |   {single:.4f}                  |   {both:.4f}                  |   {dd:.4f}")


if __name__ == "__main__":
    main()
