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

## Lean sanity check

`gaussian-brw-paper/lean/Basic.lean` is a small Lean 4 check of the exact
natural-number power identities used in the lowest-common-ancestor
second-moment bookkeeping. It verifies the prefix-pair count and the critical
power cancellation with the bundled Lean toolchain. It is intentionally not
presented as a formalization of Gaussian probability. The repository has no
probability library, so claiming a full formal proof of the tube estimate in
Lean would be misleading.
