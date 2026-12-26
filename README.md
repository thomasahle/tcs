# Gaussian branching filters for ALRW approximate nearest neighbours

This repository contains a research note on a Gaussian branching-random-walk implementation of the spherical filtering primitive used in data-dependent locality-sensitive hashing.

The note is deliberately precise about its scope. The branching construction gives the ALRW Gaussian exponent and, under the stated critical-survival input, a critical-survival overhead

\[
  \exp\!\bigl(O((\log n)^{1/3})\bigr).
\]

The spherical theorem is conditional on a stated critical Gaussian branching input. The one-coordinate continuous-time analogue is the critical branching Brownian motion estimate of Berestycki--Berestycki--Schweinsberg. The note gives the standard tube/spine motivation for the two-coordinate form needed by the filter. The note then explains how the primitive is inserted into the Andoni--Razenshteyn recursion for arbitrary Euclidean data, and which routing estimates must be charged separately. It does not claim the unresolved polylogarithmic-overhead theorem.

The main document is [`gaussian-brw-paper/paper.tex`](gaussian-brw-paper/paper.tex). The intended result is an expository technical note rather than a claim of a new unconditional improvement over the known state of the art.

The comparison with the Mogul branching-random-walk notes is in
[`gaussian-brw-paper/mogul-comparison.md`](gaussian-brw-paper/mogul-comparison.md).
It records the notation map, the second-moment argument supplied by the notes,
and the additive-slack change needed before that argument can replace the
paper's conditional zero-slack survival input.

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

The key reference for critical branching Brownian motion is Berestycki, Berestycki, and Schweinsberg, *Critical branching Brownian motion with absorption*, arXiv:1212.3821. The bivariate cone version is isolated as an explicit assumption so that its use can be checked independently.

## Status note

The exact, fully stated data-structure theorem in the source is the spherical correlation theorem. The final arbitrary-Euclidean composition is described as an interface to the existing dense-cluster recursion. It is not presented as a new proof of the complete worst-case recursion. The critical bivariate survival lemma is isolated explicitly because it is the probabilistic input that controls the stretched-exponential factor.
