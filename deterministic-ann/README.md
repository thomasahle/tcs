# Deterministic Hamming near neighbours at the ALRW tradeoff

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean proofs](lean/README.md) · [Executable example](lean/Example.lean)

This research draft studies static near-neighbour search in Hamming space. If some stored point is within distance $r$ of a query, return a stored point within $cr$. Here $c>1$ is fixed.

For dimension $D=n^{o(1)}$, the manuscript gives deterministic preprocessing time and space $n^{1+\rho_u+o(1)}$ and worst-case query time $n^{\rho_q+o(1)}$ throughout

$$
c\sqrt{\rho_q}+(c-1)\sqrt{\rho_u}\ \ge\ \sqrt{2c-1}.
$$

The balanced exponent is $1/(2c-1)$. The proof for $D=\Theta(\log n\log\log n)$ ends in Section 5. Section 6 gives the extension to subpolynomial dimension. Sections 7 and 8 give separate bounds for arbitrary dimension, with polynomial preprocessing and a factor depending on $r$ in the search term.

The [illustrated paper](paper.pdf) has one figure on each page. The [vector drawings](figures/) are part of the LaTeX source. Figures 5–7 compare Las Vegas and deterministic guarantees. See Figures 8 and 13 for the projection and deletion arguments, Figure 26 for the overlapping groups, and Figures 33 and 37 for worked examples of the two dimension reductions. Figure 43 follows a three-bit query through the lookup table and resolves a tie. Figures 44–47 explain conditional averaging, parameter rounding, the finite guard and two toy trees.

## How this compares with Las Vegas hashing

[Ahle’s Hamming filters](https://arxiv.org/abs/1704.02054v3) guarantee a common codeword for every near pair. His Theorem 1 has balanced exponent $1/c$ and Corollary 1 already gives $1/(2c-1)$ when $cr=D/2$. [Wei’s Theorem 4](https://arxiv.org/abs/1807.07527v1) gives the full ALRW tradeoff with Las Vegas guarantees and expected query time. This paper gives deterministic preprocessing and a worst-case bound for every query. The [comparison](sections/related.tex) includes the radius dependence, the role of random permutations and an example with $D=\Theta(\log n\log\log n)$.

## How the construction works

A node removes dense groups onto smaller spheres. On the remaining points it chooses several projections by conditional expectation. For each possible near pair, some map preserves its angle. Each map also preserves enough data pairs to bound the probability of drawing an oversized cap. Deleting those caps **before** choosing the cover gives a worst-case child size. A second conditional expectation chooses the cover and limits both data replication and query branching.

## What Lean checks

The [executable constructor](lean/DetANN/Algorithm.lean) takes rational $c>1$, a rational space exponent $\rho_u\ge0$ and the input points. One index serves all queries and radii. Its finite guard selects exact scanning when the estimates for the tree are insufficient. The construction is asymptotic, with extremely large finite enumerations.

* `Rational.index_promised` proves the requested guarantee for every finite input.
* `Rational.index_alrw` proves the ALRW exponents for the sum of node populations, stored cells and query loop counts for every fixed polylogarithmic dimension bound. For real constants, `Rational.algorithm_alrw` takes two integer mesh indices.
* The [query](lean/DetANN/Packed.lean) uses sign arrays and Boolean lookup tables. Lean proves it returns the same index as the geometric search, including ties.

The executable preprocessor counts pairs directly. The manuscript proves the faster preprocessing bound using aggregated moments. The [guide](lean/README.md) describes the checked counts and separates them from the bit-cost and larger-dimension arguments.

## Reproduce the artifacts

From this directory, build the PDF with [Tectonic](https://tectonic-typesetting.github.io/).

```sh
tectonic paper.tex
```

With [Elan](https://lean-lang.org/install/) installed, check the formal proofs with the pinned Lean and Mathlib versions.

```sh
cd lean
lake exe cache get
./verify.sh
```

The optional `./verify.sh --with-brw` also checks the exponent conversion against the [Gaussian branching paper](../gaussian-brw-paper/lean/). It compiles two sibling modules in a temporary directory without changing that project.

The manuscript and formalization were prepared with OpenAI Codex. The results are presented for review.
