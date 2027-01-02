# Deterministic Hamming near neighbours at the ALRW tradeoff

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Lean proofs](lean/README.md) · [Executable example](lean/Example.lean)

This research draft studies static near-neighbour search in Hamming space. If some stored point is within distance $r$ of a query, return a stored point within $cr$. Here $c>1$ is fixed.

For dimension $D=n^{o(1)}$, the manuscript gives deterministic preprocessing time and space $n^{1+\rho_u+o(1)}$ and worst-case query time $n^{\rho_q+o(1)}$ throughout

$$
c\sqrt{\rho_q}+(c-1)\sqrt{\rho_u}\ \ge\ \sqrt{2c-1}.
$$

The balanced exponent is $1/(2c-1)$. The proof for $D=\Theta(\log n\log\log n)$ ends in Section 5. Section 6 gives the extension to subpolynomial dimension. Sections 7 and 8 give separate bounds for arbitrary dimension, with polynomial preprocessing and a factor depending on $r$ in the search term.

The [illustrated paper](paper.pdf) has one figure on each page. The [vector drawings](figures/) are part of the LaTeX source. See Figures 5 and 10 for the projection and deletion arguments, Figure 23 for the overlapping groups, and Figures 30 and 34 for worked examples of the two dimension reductions. Figure 40 follows a three-bit query through the lookup table and resolves a tie.

## How the construction works

A node removes dense groups onto smaller spheres. On the remaining points it chooses several projections by conditional expectation. For each possible near pair, some map preserves its angle. Each map also preserves enough data pairs to bound the probability of drawing an oversized cap. Deleting those caps **before** choosing the cover gives a worst-case child size. A second conditional expectation chooses the cover and limits both data replication and query branching.

The method is asymptotic. The finite enumerations in the proof have very large constants. For every polylogarithmic dimension bound, the [asymptotic Lean theorem](lean/DetANN/Index.lean) gives one index for all queries and radii and proves the full ALRW exponents for the sum of input populations, stored cells and query loop counts.

The [query](lean/DetANN/Packed.lean) is executable given a compiled tree. It uses sign arrays and Boolean lookup tables. Lean proves it returns the same index as the geometric search, including ties. Preprocessing uses classical finite choices in Lean. The [guide](lean/README.md) separates the checked results from the efficient evaluation, bit-cost and larger-dimension arguments in the paper.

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
