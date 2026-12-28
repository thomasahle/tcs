# Lean formalization

This directory contains a Mathlib 4.29 project for the finite and analytic
pieces of the BRW proof. `lean-toolchain` pins Lean 4.29.0 and `lakefile.lean`
pins Mathlib v4.29.0.

The checked files are:

- `Basic.lean` and `FiniteProbability.lean` prove the original finite counting
  identities.
- `BRW/Algebra.lean` proves the real exponent identities, including the near
  rate and far-candidate algebra, and the nonnegative endpoint-multiplier
  identities used in the correlated Gaussian Markov bound.
- `BRW/PaleyZygmund.lean` proves the finite Paley--Zygmund inequality.
- `BRW/LCA.lean` proves the finite lowest-common-ancestor counts and an
  abstract second-moment implication.
- `BRW/FiniteProduct.lean` proves multiplication of uniform finite product
  probabilities.
- `BRW/Gaussian.lean` proves the scalar Gaussian Chernoff bound directly from
  Mathlib's Gaussian MGF and integral Markov inequality.
- `BRW/GaussianShift.lean` proves the pointwise scalar Gaussian translation
  likelihood ratio.
- `BRW/PathChange.lean` proves the corresponding finite-dimensional product
  density identity for a translated Gaussian path, including collection of the
  exponent into the path sum and length, plus lower and upper likelihood bounds
  when the path endpoint sum is bounded, and the independent two-coordinate
  product density identity with its corresponding lower and upper bounds.
- `BRW/ResourceAlgebra.lean` proves the deterministic conversion from the
  endpoint powers at `N = n^L` to the ALRW data, query, and far-candidate
  exponents.
- `BRW/WeightedFinite.lean` proves the finite event-summation inequalities
  that lift pointwise lower and upper likelihood bounds to a finite weighted
  path family.
- `BRW/TubeFinite.lean` combines the two-coordinate path likelihood bounds
  with those finite summation inequalities.  It remains a finite-dimensional
  statement and does not construct a path-space probability measure.
- `BRW/Doob.lean` exposes Mathlib's weak-$L^1$ Doob inequality in the form used
  by the tube proof.
- `BRW/TubeElementary.lean` proves the deterministic norm and path-event
  implications used by the tube argument, including finite prefix-sum tube
  endpoint bookkeeping and the support-function bounds for a rectangular tube.
- `BRW/Critical.lean` proves the complete finite second-moment survival bound
  from the two moment estimates supplied by the analytic tube calculation,
  including the exact depth-weight cancellation.
- `BRW/Amplification.lean` proves the independent-table failure and success
  inequalities used to turn a one-table hit probability into constant success.
- `BRW/Scope.lean` proves the elementary scope guards used in the paper.  In
  particular, an exact correlation assumption does not encode monotonicity,
  every finite-bit generator has finite range, and an injective lazy-node
  charging map gives the claimed finite node bound.

The paper's two-dimensional Gaussian tube estimate, Anderson shift inequality,
full path-space product construction, and the complete spherical data-structure
resource theorem are not yet mechanized here. They are proved in the paper
from the explicitly stated analytic inputs. The Lean files contain no `sorry`
or project-local `axiom`. The three scope exclusions in the paper remain
explicit: exact correlation is not extended to all larger correlations,
finite-bit Gaussian edge generation is not claimed, and the
arbitrary-Euclidean dense-cluster recursion is not claimed. `Critical.lean`
ensures that once the analytic moment bounds are supplied, the survival step
itself is fully checked rather than being left as prose.

To check the project on the Slurm farm, build this directory with Lean 4.29 and
run `lake build BRW`, followed by the standalone `Basic.lean` and
`FiniteProbability.lean` checks. Generated `.lake` files and Lean object files
are ignored by `.gitignore`.
