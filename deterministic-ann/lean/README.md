# Lean verification guide

[Manuscript](../paper.pdf) · [Library entry point](DetANN.lean) · [Axiom audit](Audit.lean)

This project uses Lean 4.29.0 and Mathlib v4.29.0. The dependency revisions are locked by `lake-manifest.json`. From this directory run

```sh
lake exe cache get
./verify.sh
```

The first command downloads the Mathlib build cache. The script runs `lake build DetANN`, checks the axiom dependencies of every declaration in the imported project modules, runs the [storage regressions](Storage.lean) and [lookup and construction examples](Example.lean), and runs `lake env leanchecker --verbose DetANN` to replay their declarations in Lean's kernel. The audit allows `propext`, `Classical.choice` and `Quot.sound`. An admitted proof would introduce `sorryAx` and fail the audit.

## Main statements

Fix rational $c>1$ and a rational space exponent $\rho_u\ge0$. Let $\rho_q\ge0$ satisfy

$$
c\sqrt{\rho_q}+(c-1)\sqrt{\rho_u}\ge\sqrt{2c-1}.
$$

There are three executable constructors. The first takes no radius and applies to all positive subpolynomial dimension sequences. The second keeps the dependence on $D,r$ explicit. Both use the third as a leaf.

### All radii in subpolynomial dimension

[`Bundle.index`](DetANN/Bundle.lean) takes `c u P`. For each integer radius from 1 to $D$ it builds a structure, and `Bundle.answer` chooses the closest returned index using the original distances. For $D=0$ it uses a single slot. The [exact match lemma](DetANN/Exact.lean) proves that the radius-one structure also recovers a point of distance zero whenever present.

For every nonempty $P$ and query $y$, `Bundle.index_correct` gives an output index $i$ with $d_H(P_i,y)\le c\,d_H(P_j,y)$ for **every** $j$. The promised-radius form `Bundle.index_promised` allows real radii. For every $\eta>0$ the theorem [`Bundle.index_alrw`](DetANN/Subpoly.lean) gives, eventually and uniformly for $1\le D\le n^{\min(\eta/5,1)}$,

$$
\mathrm{cells}\le n^{1+\rho_u+\eta},\qquad \mathrm{ticks}(y)\le n^{\rho_q+\eta}\quad\text{for all queries }y.
$$

The corollary `Bundle.subpolynomial` takes an arbitrary dimension function $D(n)$ which is eventually positive and eventually at most $n^\delta$ for each $\delta>0$. The construction uses no dimension growth bound or error budget as input. For real constants, `Bundle.algorithm_alrw` specifies three input integers $A_0,G_0,\lceil c+2\rceil$ for `Bundle.assemble`.

[Benchmarks](DetANN/Benchmarks.lean) specializes the executable theorem to the three choices below. Each result assumes only a rational approximation factor $c>1$ and supplies both the update and query exponents.

| Lean corollary | $\rho_u$ | $\rho_q$ |
| --- | --- | --- |
| `Bundle.near_linear_index` | $0$ | $(2c-1)/c^2$ |
| `Bundle.balanced_index` | $1/(2c-1)$ | $1/(2c-1)$ |
| `Bundle.subpoly_query_index` | $(2c-1)/(c-1)^2$ | $0$ |

In the same file, `Ahle.gap`, `Ahle.strict`, `Ahle.at_half` and `Ahle.limit` compare the balanced exponent with the leading term $(1-cz)/(c(1-z))$ in [Ahle’s Corollary 1](https://arxiv.org/abs/1704.02054v3), where $z=r/D$. The theorem `Ahle.figure_six` checks the plotted gap of $2/21$. These checks concern the formulas in the comparison. The Las Vegas data structure and its error terms are taken from the cited paper.

[Seeds](DetANN/Seeds.lean) checks the qualification on page 8. For a finite uniform seed space, `Seeds.boolean` takes three expected bounds, for construction time, storage and query time. It proves that the greedy algorithm selects at most $D+1$ seeds. Each selected seed meets six times the first two budgets and every promised query has some selected seed meeting six times its time budget. The example runs the seven-query instance in Figure 8. The selector inspects the full cost table and is independent of the efficient construction.

### One radius in arbitrary dimension

[`Large.index`](DetANN/Large.lean) takes `c u r P`. Theorem `Large.index_promised` handles all finite inputs and natural radii, including the scan cases. The theorem [`Large.index_alrw`](DetANN/LargeALRW.lean) proves that for every $\eta>0$ and all sufficiently large $n$, for all $1\le r\le D$, data sets and queries,

$$
\mathrm{cells}\le(nD)^\eta(nD+r n^{1+\rho_u}),\qquad
\mathrm{ticks}(y)\le(nD)^\eta(D+r n^{\rho_q}).
$$

`Large.algorithm_alrw` gives the same result with the integer parameters. The counters include the original records and one final distance check. The extra charge in [`Bundle.ticks`](DetANN/Bundle.lean) allows two further distance evaluations per radius for choosing among candidates.

### A single filter tree in polylogarithmic dimension

[`Rational.index_alrw`](DetANN/Algorithm.lean) bounds the basic tree. For every fixed pair of natural numbers $d,k$ and every $\eta>0$, for all sufficiently large $n$, every $D\le(\log n)^d$ and every indexed data set of $n$ Boolean words, it proves the following bounds on the index returned by `Rational.index c u P`

$$
Z^k(w+n(D+1)+S)\le n^{1+\rho_u+\eta},\qquad
Z^k L(q)\le n^{\rho_q+\eta}\quad\text{for all queries }q.
$$

Here $w$ sums all input populations over nodes, including repeated copies, $n(D+1)$ allows for the original data, and $S$ counts compiled cells. The loop count $L(q)$ charges visited headers, signs and digits for a full key computation per inspected slot and two distance evaluations per emitted index in the total. The definitions are [`Packed.cells` and `Packed.ticks`](DetANN/Packed.lean).

[`Rational.index_correct` and `Rational.index_promised`](DetANN/Algorithm.lean) give the radius-free and promised-radius guarantees on **every finite input**. For arbitrary real constants, `Rational.algorithm_alrw` specifies the two integers needed as inputs to `Rational.assemble` and proves the same asymptotic bounds. The index is reused for every query. The size of the data structure does not depend on the query radius. The theorem covers both endpoints and the intervening curve. No hypothesis about the quality of the projections, filter probabilities, or scalar budgets remains in this theorem.

The factor $Z$ is [`Sizes.localSize`](DetANN/Overhead.lean). It allows for the full sign-tape space, the direction dictionary, the moment expansions and the numbers of maps, pivots, draws and copies. Taking $k=0$ gives the unweighted counts. Any fixed power is allowed. [`Sizes.hamming_alrw`](DetANN/Asymptotic.lean) is the underlying theorem for the abstract search tree. It bounds $w$, records and visits. `Sizes.cost_at_scale` applies to every tree with the same certificate.

## From rational inputs to a stored index

The [scale](DetANN/InputScale.lean) is the largest integer $t$ with $4^{t^{100}}\le n$ for $n\ge1$. With $a=1-1/c$ and $\gamma=\min(a+\sqrt{\rho_u}\sqrt{1-a^2},1/a)$, [Mesh](DetANN/Mesh.lean) computes $A_0=\lfloor at^2\rfloor$ and $G_0=\lfloor\gamma t^2\rfloor$. The second floor uses a finite search and a sign check before squaring. [Recipe](DetANN/Recipe.lean) supplies rational squared thresholds and integer budgets. [Rounded](DetANN/Rounded.lean) proves that powers of $1+1/t$ give sufficient sample counts and both degree limits.

The [finite guard](DetANN/Guard.lean) tests scalar bounds before materializing any tree. If the check fails, the query minimizes over the full input list. [Validity](DetANN/Validity.lean) proves that a passing input satisfies every local hypothesis and that the guard passes eventually for all $D\le2^t$. These are asymptotic choices with enormous costs. For instance, reaching $t=2$ would already require $n\ge 4^{2^{100}}$.

Given its finite parameters, [Builder](DetANN/Builder.lean) performs the recursion on rational centres and squared radii. Theorem `Rational.preprocess_spec` proves that its result equals the packed version of a certified tree. [Choose](DetANN/Choose.lean) materializes each minimizing choice in a list. A [quadrature rule](DetANN/Quadrature.lean) computes conditional expectations of order-$d$ functions on $m$ bits in at most $(2m+1)^d$ evaluations. For the projection objective $m=M b D$ and $d=\max(8,4p)$, [the number of evaluations per trial](DetANN/QuadratureSize.lean) is at most $Z$. For cap draws, [DrawScores](DetANN/DrawScores.lean) factors the conditional objective into single-tape averages.

## From geometry to a discrete search

Each stored sign row yields a digit $D+\langle s,q\rangle$ in base $2D+1$. [`Scale.compileGate_accept`](DetANN/Lookup.lean) proves that a lookup at the resulting address makes the same decision as the cap test, including live masks and zero images. Each node stores at most $MbD$ signs and $MT(2D+1)^b$ query bits. The [walk](DetANN/Packed.lean) threads a list through the children in depth-first order. [`Scale.Tree.pack_answer`](DetANN/Compile.lean) proves the same answer as the geometric specification. The [local charge](DetANN/Charges.lean) includes vacant child slots and the signs and bits of every gate.

The [executable example](Example.lean) checks Figure 45. Two sign rows produce digits 5 and 3 from the query 101. Reading address $5+7\cdot 3=26$ keeps the first draw. The candidate indices are 2, 1 and 0, each at Hamming distance one. Minimization returns 0. Additional checks exercise repeated indices, an unconditional child and an empty index. Figure 49 illustrates two direct calls to `preprocess` on the one-bit cube. They force the pivot and cap branches with small toy budgets. The example verifies the candidates, answers and cell counts, also testing the guarded public interface, quadrature and parameter rounding.

## The two dimension reductions

For the larger inputs let $p=\lfloor t/192\rfloor$ and $H=2^p$. In the Lean sources `size p` denotes $H$. This is the scale of Sections 7 and 8. The [block tree](DetANN/Views.lean) divides a word of length $2^s$ using one cyclic shift per row per batch. For each query a strict majority of blocks give simultaneous estimates for every stored word. [`Blocks.play_bound`](DetANN/Tournament.lean) proves the guarantee for the binary tournament even when the bad blocks are arbitrary. All blocks below each match vote. [`Blocks.make_valid`](DetANN/ViewTree.lean) tracks the additive error, stored cells and query loops through the recursion. [`Blocks.angular_margin`](DetANN/Margin.lean) shows the leaves have enough slack to give factor $c-1/t^2$.

The [materialized tables](DetANN/Tables.lean) return vectors with separate read operations. This distinction matters in Lean. A function returning a lookup function can be compiled with an extra key argument, which moves table construction into the lookup. The [storage regressions](Storage.lean) count initializations across repeated reads and check that all entries share one set of greedy decisions. These tests run outside the theorem library.

The [parity sketch](DetANN/SketchScale.lean) fixes the bucket of every coordinate by greedy minimization of a rational product objective. A test for a data difference lower-bounds its average odd count up to a cutoff. A test for each outside coordinate bounds how often it hits an odd bucket. [`Parity.Protected.promised`](DetANN/SketchDistance.lean) converts these two properties into the Hamming guarantee after accounting for the additive error. [`Parity.entries_eq`](DetANN/SketchArray.lean) counts $DT$ stored preimage entries, so one pass through the lists reads $D$ input bits per repetition. [`Large.factor_small`](DetANN/LargeRate.lean) proves the overhead of the recursive reduction is subpolynomial.

[`Example.lean`](Example.lean) runs the vote from Figure 34 and checks both conditional means and all three outcomes from Figure 37. It also checks the exact assignments and rational scores for the two greedy constructors on tiny domains, as well as exact matches, zero-bit words, a radius larger than the dimension and an empty index. The toy tests exercise the building blocks separately. The asymptotic size guard selects scanning on inputs of these sizes.

## Finite construction

[`Scale.hamming_index`](DetANN/Hamming.lean) is the finite search theorem. For every nonempty indexed data set of Boolean words, under [`Scale.TreeParams`](DetANN/Routing.lean) and positive angular tolerance, it gives one tree for **all** queries and radii. Its answer is the closest tested point with ties broken by index order. Its Hamming distance is at most $c$ times that to every data point. The corollary `Scale.HammingIndex.promised` gives the promised-radius form.

[`Scale.sphere_tree`](DetANN/Search.lean) builds the recursive structure on any one sphere of integer grid points. The proof uses separate finite budgets $F,C$ for size and radius steps. For $l$ test indices, $A=B(4DU^2+1)$ radius slots and $G$ size branches, set

$$
W(G)=(l+1)(2A+1)^C(2G+1)^F.
$$

The theorem bounds occupied records and stored test indices by $nW(1+M K_u)$ and visited records and tests by $W(1+M K_q)$. A leaf holding a single index counts once. The query algorithm in [Tree](DetANN/Tree.lean) uses no copy of an internal node's input population. `Tree.probe_count` bounds the number of distinct candidates by the traversal count. The proof object `Tree.Assembled` records the [peeling history](DetANN/Peeling.lean), pivot slots, representatives, conditional minimizations, and exact child lists. Its integer index is $w$. The proof object is discarded at query time.

[`Scale.sphere_level`](DetANN/Representatives.lean) is the result for a sparse sphere of grid points. Given a nonempty finite list, a common positive squared radius, the input correlation bound and scalar parameter inequalities, it constructs representatives and a plan of projections and cap tables. The same plan works for every grid query and every squared distance threshold. For any near point, either a representative is within the allowed distance or the point and the query go to a common child.

[`Scale.Level`](DetANN/Level.lean) bounds the number of children containing a data point by `maps * ku`, the number followed by any query by `maps * kq`, and each child's fraction of the parent list by `shrink`. It counts every repeated tape. [`Scale.Built`](DetANN/Level.lean) records minimizing conditional-expectation traces for the projection signs and for the selected cap tapes. The trace permits any minimizing choice in a tie.

[`radius_children`](DetANN/Spheres.lean) and [`Scale.size_split`](DetANN/Routing.lean) give the two kinds of children at a general node. The parameter `s.τ` is the paper's angular threshold $\delta$, and $B$ is the number of pivot slots. The squared radius is called $R$ in these files. Each pivot can retain points covered by a previous one. This costs at most the same bound on radius branching. The residual may take the single direct child whenever it already meets the size bound. The query rule uses the centre, projection signs, tapes and cached live bits.

## Where the hypotheses enter

* [`ProjectionParams`](DetANN/Projection.lean) bounds an explicit tensor and moment budget. The input directions have unit norm. The resulting guarantees quantify over **all** real unit directions for the norm test and over **every** map for the stored pair test.
* [`CapParams`](DetANN/CapTable.lean) specifies a lower bound on the joint mass after deletion, the margin and repeat count for the tilted estimate, and sufficient integer budgets for both degrees and the number of draws. The table uses the projected correlation threshold. The executable construction uses $(A_0-4)/t^2$.
* [`Scale.Valid`](DetANN/Level.lean) connects these budgets. The inequality `few` uses the original bound `sparse` plus three times the per-map error fraction. It implies the input to the tuple deletion bound.
* [`Scale.RepParams`](DetANN/Representatives.lean) gives sufficient conditions on the representative count, the allowed mean direction, and the angular slack. The existence proof obtains a clean tuple by counting. The executable construction uses the stronger per-point bound from peeling to choose the representatives greedily.

[`Sizes.admissible`](DetANN/Admissible.lean) discharges all these hypotheses. Lean chooses the largest $t$ with $4^{t^{100}}\le n$, then uses $2^{t^2}$ maps for every $D\le 2^t$. These choices simplify the limits. The manuscript gives another valid scale and smaller tables based on measured hit frequencies.

The proofs compare the executable rational choices to geometric statements over the reals. The checked counts are input populations, cells and query loops. The executable version counts pairs directly. Section 5 obtains the sharper preprocessing time with moment aggregation and faster detection of dense groups. The running time of preprocessing, the bit lengths, the faster method of Section 6 and the optional lattice estimates of Appendix A are manuscript arguments. The proof of the larger Hamming results uses Sections 7 and 8. The formalized resource inequalities refer to the displayed counters, with no assumption about the runtime of the Lean interpreter.

## Proof map

| Argument | Lean source and entry points |
| --- | --- |
| Finite averages and deterministic choices | [Finite](DetANN/Finite.lean), [Conditioning](DetANN/Conditioning.lean) · `exists_greedy`, `greedy_bound` |
| Boolean embedding and norms | [Vectors](DetANN/Vectors.lean) · `hamming_eq_sqn`, `boolean_sphere` |
| Sign sums and independent samples | [Moments](DetANN/Moments.lean), [Independent](DetANN/Independent.lean) · `sign_moment`, `sample_moment` |
| Projection objective | [SignMatrix](DetANN/SignMatrix.lean), [Uniform](DetANN/Uniform.lean), [Projection](DetANN/Projection.lean) · `projection_family` |
| Two angular guarantees | [Angles](DetANN/Angles.lean) · `Guarantees.good_angle`, `Guarantees.pair_count` |
| Exponential moments and joint lower bound | [Signs](DetANN/Signs.lean), [CapBounds](DetANN/CapBounds.lean), [Tradeoff](DetANN/Tradeoff.lean) · `cap_pair` |
| ALRW algebra | [Tradeoff](DetANN/Tradeoff.lean) · `frontier`, `alrw`, `balanced` |
| Tuples and deletion | [Tuples](DetANN/Tuples.lean), [Deletion](DetANN/Deletion.lean) · `clean_inside`, `deletion`, `mass_survives` |
| Greedy selection | [Selection](DetANN/Selection.lean), [Budget](DetANN/Budget.lean), [CapTable](DetANN/CapTable.lean) · `cap_table` |
| Complete filter level | [Level](DetANN/Level.lean), [Grid](DetANN/Grid.lean) · `Scale.filter_level`, `Scale.grid_level` |
| Representative test | [Representatives](DetANN/Representatives.lean) · `representative_test`, `Scale.sphere_level` |
| Peeling and distance classes | [Peeling](DetANN/Peeling.lean), [Spheres](DetANN/Spheres.lean) · `peel`, `radius_children` |
| Residual routing | [Routing](DetANN/Routing.lean) · `Scale.size_split`, `Scale.enter_cached` |
| Budgets and recursive composition | [Accounting](DetANN/Accounting.lean), [Tree](DetANN/Tree.lean), [Join](DetANN/Join.lean) · `allowance_step`, `Scale.Tree.handles_node` |
| Finite tree and Hamming answers | [Search](DetANN/Search.lean), [Hamming](DetANN/Hamming.lean) · `Scale.sphere_tree`, `Scale.hamming_index` |
| Logarithmic rates and concrete parameters | [Rate](DetANN/Rate.lean), [Parameters](DetANN/Parameters.lean), [Shrink](DetANN/Shrink.lean) · `Sizes.shrink_rate`, `Sizes.discarded_small` |
| Finite hypotheses discharged | [CapRates](DetANN/CapRates.lean), [ProjectionRates](DetANN/ProjectionRates.lean), [Admissible](DetANN/Admissible.lean) · `Sizes.admissible` |
| Local sizes and depths | [Overhead](DetANN/Overhead.lean), [Depth](DetANN/Depth.lean) · `Sizes.local_rate`, `Sizes.scaled_cost` |
| Abstract asymptotic theorem | [InputScale](DetANN/InputScale.lean), [Curve](DetANN/Curve.lean), [Asymptotic](DetANN/Asymptotic.lean) · `Sizes.hamming_alrw` |
| Executable gate and tree | [Lookup](DetANN/Lookup.lean), [Packed](DetANN/Packed.lean), [Compile](DetANN/Compile.lean) · `Scale.compileGate_accept`, `Lookup.Packed.answer`, `Scale.Tree.pack_answer` |
| Compiled index and asymptotic counts | [Charges](DetANN/Charges.lean), [Index](DetANN/Index.lean) · `Scale.Tree.cells_pack`, `Scale.Tree.ticks_pack`, `Sizes.packed_alrw` |
| Order of the sign objective | [Local](DetANN/Local.lean), [SignOrder](DetANN/SignOrder.lean), [Quadrature](DetANN/Quadrature.lean), [QuadratureSize](DetANN/QuadratureSize.lean) · `projection_average`, `Sizes.quadrature_cost` |
| Finite minimization | [DrawScores](DetANN/DrawScores.lean), [Choose](DetANN/Choose.lean) · `drawScore_cast`, `minimizeBits_spec`, `minimizeDraws_spec` |
| Exact rational level | [RationalProjection](DetANN/RationalProjection.lean), [RationalTests](DetANN/RationalTests.lean), [RationalPlan](DetANN/RationalPlan.lean), [RationalGate](DetANN/RationalGate.lean) · `Rational.level`, `Rational.gate_spec` |
| Pivots, representatives and child lists | [PivotSearch](DetANN/PivotSearch.lean), [Pick](DetANN/Pick.lean), [RationalSphere](DetANN/RationalSphere.lean), [RationalSize](DetANN/RationalSize.lean) · `findPivots_trace`, `pick_spec`, `Rational.size_spec` |
| Recursive construction | [Order](DetANN/Order.lean), [Builder](DetANN/Builder.lean) · `Rational.preprocess_spec` |
| Rational scalar choices | [Rounded](DetANN/Rounded.lean), [Recipe](DetANN/Recipe.lean), [Mesh](DetANN/Mesh.lean) · `Sizes.budget_lim`, `Rational.settings_eq`, `Rational.second_eq` |
| Executable index | [Guard](DetANN/Guard.lean), [Validity](DetANN/Validity.lean), [Algorithm](DetANN/Algorithm.lean) · `Rational.guarded`, `Rational.eventual_ready`, `Rational.index_promised`, `Rational.index_alrw` |

| Argument in Sections 7–8 | Lean source and entry points |
| --- | --- |
| Rational product objectives | [ProductTest](DetANN/ProductTest.lean), [Cyclic](DetANN/Cyclic.lean), [Exposure](DetANN/Exposure.lean) · `chooseAll_bound`, `Blocks.product_test` |
| Equal partitions and simultaneous estimates | [BlockGram](DetANN/BlockGram.lean), [Majority](DetANN/Majority.lean), [BlockStep](DetANN/BlockStep.lean) · `Blocks.Gram.most`, `Blocks.simultaneous` |
| Voting, error and depth | [Tournament](DetANN/Tournament.lean), [BlockScale](DetANN/BlockScale.lean), [BlockDepth](DetANN/BlockDepth.lean) · `Blocks.play_bound`, `Blocks.votes_eq`, `Blocks.loss_final` |
| Recursive construction and costs | [Tables](DetANN/Tables.lean), [Views](DetANN/Views.lean), [ViewCost](DetANN/ViewCost.lean), [ViewTree](DetANN/ViewTree.lean) · `Blocks.make_valid` |
| Leaf accuracy and availability | [Margin](DetANN/Margin.lean), [LeafLimit](DetANN/LeafLimit.lean) · `Blocks.reduced_correct`, `Blocks.eventual_leaves` |
| Parity signs and partial expectations | [Parity](DetANN/Parity.lean), [ParityValues](DetANN/ParityValues.lean), [SketchTest](DetANN/SketchTest.lean) · `Parity.initial`, `Parity.final_value`, `Parity.measured` |
| Protecting data differences | [SketchAverages](DetANN/SketchAverages.lean), [SketchDistance](DetANN/SketchDistance.lean), [SketchScale](DetANN/SketchScale.lean) · `Parity.makeLabels_spec`, `Parity.Protected.promised` |
| Sketch layout and error | [SketchArray](DetANN/SketchArray.lean), [SketchAllowance](DetANN/SketchAllowance.lean) · `Parity.entries_eq`, `Parity.wide_answer` |
| Explicit dimension and radius factors | [Large](DetANN/Large.lean), [LargeCost](DetANN/LargeCost.lean), [LargeRate](DetANN/LargeRate.lean), [LargeALRW](DetANN/LargeALRW.lean) · `Large.index_promised`, `Large.index_alrw` |
| All radii, including exact matches | [Exact](DetANN/Exact.lean), [Bundle](DetANN/Bundle.lean), [BundleRate](DetANN/BundleRate.lean), [Subpoly](DetANN/Subpoly.lean) · `Large.assemble_exact`, `Bundle.index_correct`, `Bundle.subpolynomial` |

## Comparison with Gaussian branching

In the full repository run `./verify.sh --with-brw`. This adds [CompareBRW.lean](CompareBRW.lean), importing [BRW.ResourceAlgebra](../../gaussian-brw-paper/lean/BRW/ResourceAlgebra.lean) and its dependency [BRW.Algebra](../../gaussian-brw-paper/lean/BRW/Algebra.lean) from the sibling paper. The script writes their object files to a temporary directory.

For correlation $a$ and threshold ratio $\gamma$, `gaussian_parameters` uses the two papers' actual definitions. Set $u=\sqrt{\rho_u}$ and $q=\sqrt{\rho_q}$. It proves $L=J$, $JA^2=1$, $JB^2=\gamma^2$ and Gaussian joint rate one at the normalized thresholds $A,B$. This holds at both endpoints as well as in the interior. All default proofs build independently of the comparison.
