# Lean formalization

This directory contains a Mathlib 4.29 project for the finite and analytic
pieces of the BRW proof. `lean-toolchain` pins Lean 4.29.0 and `lakefile.lean`
pins Mathlib v4.29.0.

The checked files are:

- `Basic.lean` and `FiniteProbability.lean` prove the original finite counting
  identities.
- `BRW/Algebra.lean` proves the real exponent identities, including the near
  rate and far-candidate algebra.
- `BRW/PaleyZygmund.lean` proves the finite Paley--Zygmund inequality.
- `BRW/LCA.lean` proves the finite lowest-common-ancestor counts and an
  abstract second-moment implication.
- `BRW/FiniteProduct.lean` proves multiplication of uniform finite product
  probabilities.
- `BRW/Gaussian.lean` proves the scalar Gaussian Chernoff bound directly from
  Mathlib's Gaussian MGF and integral Markov inequality.
- `BRW/GaussianShift.lean` proves the pointwise scalar Gaussian translation
  likelihood ratio.
- `BRW/Doob.lean` exposes Mathlib's weak-$L^1$ Doob inequality in the form used
  by the tube proof.
- `BRW/TubeElementary.lean` proves the deterministic norm, path-event, and
  finite union-bound implications used by the tube argument.

The paper's two-dimensional Gaussian tube estimate, Anderson shift inequality,
full product-path construction, and the complete spherical data-structure
resource theorem are not yet mechanized here. They are proved in the paper
from the explicitly stated analytic inputs. The Lean files contain no `sorry`
or project-local `axiom`. The three scope exclusions in the paper remain
explicit: exact correlation is not extended to all larger correlations,
finite-bit Gaussian edge generation is not claimed, and the
arbitrary-Euclidean dense-cluster recursion is not claimed.

To check the project on the Slurm farm, build this directory with Lean 4.29 and
run `lake build BRW`, followed by the standalone `Basic.lean` and
`FiniteProbability.lean` checks. Generated `.lake` files and Lean object files
are ignored by `.gitignore`.
