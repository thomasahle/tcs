# Gaussian branching filters for ALRW approximate nearest neighbours

This repository contains a research note on a Gaussian branching-random-walk implementation of the spherical filtering primitive used in data-dependent locality-sensitive hashing.

The note is deliberately precise about its scope. The branching construction gives the ALRW Gaussian exponent and a proved critical-survival overhead

\[
  \exp\!\bigl(O((\log n)^{1/3})\bigr).
\]

The spherical theorem is now unconditional for the stated exact-correlation planted promise. Its critical Gaussian branching estimate is proved directly by a centered-walk tube bound and a second-moment argument. The note then explains how the primitive interfaces with the Andoni--Razenshteyn recursion for arbitrary Euclidean data, and which routing estimates remain separate. It does not claim the unresolved polylogarithmic-overhead theorem or the extension from exact correlation to every larger near-pair correlation.

The main document is [`gaussian-brw-paper/paper.tex`](gaussian-brw-paper/paper.tex). The intended result is an expository technical note rather than a claim of a new unconditional improvement over the known state of the art.

The finite BRW-versus-flat-filter experiment is in [`gaussian-brw-paper/experiments/`](gaussian-brw-paper/experiments/). It includes the deterministic-seed script, raw CSV data, and plot. The experiment is evidence about finite query work, not an asymptotic proof.

The comparison with the Mogul branching-random-walk notes is in
[`gaussian-brw-paper/mogul-comparison.md`](gaussian-brw-paper/mogul-comparison.md).
It records the notation map and the second-moment argument used to make the
spherical theorem unconditional after adding algorithmic tube slack.

## Build

A TeX installation is required. For example,

```text
cd gaussian-brw-paper
pdflatex paper.tex
pdflatex paper.tex
```

The source and rendered PDF live in `gaussian-brw-paper/`.
The checked-in PDF predates the latest source-only formalization-status edits.
No TeX engine is available in the current environment, so it was not
regenerated here.

## Contents

1. Gaussian tail algebra for the full ALRW parameter curve.
2. A constant-branching Gaussian branching-random-walk filter family.
3. Output-sensitive traversal and expected space.
4. The critical branching-survival estimate giving the `exp((log n)^(1/3))` factor.
5. The spherical data structure theorem.
6. The interface with the standard dense-cluster recursion.
7. A discussion of why the construction does not give a polylogarithmic overhead.

The key reference for the historical one-dimensional analogue is Berestycki, Berestycki, and Schweinsberg, *Critical branching Brownian motion with absorption*, arXiv:1212.3821. The present note does not rely on that continuous-time result.

## Status note

The exact, fully stated data-structure theorem in the source is the exact-correlation planted spherical theorem. The final arbitrary-Euclidean composition is described as an interface to the existing dense-cluster recursion. It is not presented as a new proof of the complete worst-case recursion. The extension from exact correlation to all larger near-pair correlations is also left explicit rather than assumed.

## Lean formalization status

The Lean project checks the exponent algebra, finite product probabilities,
scalar Gaussian Chernoff and translation identities, deterministic tube
geometry, weak-$L^1$ Doob interface, lowest-common-ancestor counting,
Paley--Zygmund survival, critical depth cancellation, and independent-table
amplification. It also checks the finite-dimensional product Gaussian
likelihood-ratio identity used by the change-of-measure calculation and the
finite tilted-path likelihood bounds, rectangular-tube support inequalities,
independent two-coordinate path densities, and lazy-materialization charging
bound, including two-coordinate lower and upper tilted-tube bounds. The
`BRW/WeightedFinite.lean` and `BRW/TubeFinite.lean` files additionally check
the finite event-summation step that lifts pointwise pair-path bounds to any
finite path family.
`BRW/Critical.lean` proves the
complete finite survival implication from the first and second moment bounds
used by the paper.
`BRW/ResourceAlgebra.lean` checks the deterministic exponent conversion used
in the spherical resource calculation.

The two-dimensional Gaussian tube estimate, Anderson's Gaussian shift
inequality, the path-space (as opposed to finite-dimensional density)
change-of-measure construction, and the complete
arbitrary-Euclidean dense-cluster recursion remain explicit paper-level
arguments. The exact-correlation promise, finite-bit implementation, and
Euclidean recursion are not silently strengthened in the Lean files.

## Other projects in this repository

- [`hyplsf/`](hyplsf/): *Distributional Near-Neighbor Search: Optimal Data-Dependent Trade-offs Beyond Metrics* (Ahle and Knudsen). The main document is `hyplsf/dnns.tex`; build it with `latexmk -pdf -shell-escape -outdir=build dnns.tex` inside `hyplsf/`. The folder moved here, with its history, from `thomasahle/notes` on 2026-12-29.
