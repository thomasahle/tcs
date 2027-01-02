# Lean verification guide

[Manuscript](../paper.pdf) · [Library entry point](DetANN.lean) · [Axiom audit](Audit.lean)

This project uses Lean 4.29.0 and Mathlib v4.29.0. The dependency revisions are locked by `lake-manifest.json`. From this directory run

```sh
lake exe cache get
./verify.sh
```

The first command downloads the Mathlib build cache. The script runs `lake build DetANN`, checks the axiom dependencies of every declaration in the imported project modules, and runs `lake env leanchecker --verbose DetANN` to replay their declarations in Lean's kernel. The audit allows `propext`, `Classical.choice` and `Quot.sound`. An admitted proof would introduce `sorryAx` and fail the audit.

## Main statements

[`Scale.sphere_level`](DetANN/Representatives.lean) is the result for a sparse sphere of grid points. Given a nonempty finite list, a common positive squared radius, the input correlation bound and scalar parameter inequalities, it constructs representatives and a plan of projections and cap tables. The same plan works for every grid query and every squared distance threshold. For any near point, either a representative is within the allowed distance or the point and the query go to a common child.

[`Scale.Level`](DetANN/Level.lean) bounds the number of children containing a data point by `maps * ku`, the number followed by any query by `maps * kq`, and each child's fraction of the parent list by `shrink`. It counts every repeated tape. [`Scale.Built`](DetANN/Level.lean) records minimizing conditional-expectation traces for the projection signs and for the selected cap tapes. The trace permits any minimizing choice in a tie.

## Where the hypotheses enter

* [`ProjectionParams`](DetANN/Projection.lean) bounds an explicit tensor and moment budget. The input directions have unit norm. The resulting guarantees quantify over **all** real unit directions for the norm test and over **every** map for the stored pair test.
* [`CapParams`](DetANN/CapTable.lean) specifies a lower bound on the joint mass after deletion, the margin and repeat count for the tilted estimate, and sufficient integer budgets for both degrees and the number of draws. The table uses the projected correlation threshold. In the basic construction this is $a-4/t^2$, with $a=1-1/c$.
* [`Scale.Valid`](DetANN/Level.lean) connects these budgets. The inequality `few` uses the original bound `sparse` plus three times the per-map error fraction. It implies the input to the tuple deletion bound.
* [`Scale.RepParams`](DetANN/Representatives.lean) gives sufficient conditions on the representative count, the allowed mean direction, and the angular slack. Lean obtains a clean tuple by counting. Section 5 gives the faster greedy search using the stronger per-point sparsity certificate from peeling.

The finite proofs use exact real arithmetic and classical finite choices. The manuscript supplies the rational implementations, local bit costs, the dense-group preprocessing algorithm, the asymptotic instantiation of the numerical bounds, and the extensions in Sections 6–8 and Appendix A.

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

## Comparison with Gaussian branching

In the full repository run `./verify.sh --with-brw`. This adds [CompareBRW.lean](CompareBRW.lean), importing [BRW.ResourceAlgebra](../../gaussian-brw-paper/lean/BRW/ResourceAlgebra.lean) and its dependency [BRW.Algebra](../../gaussian-brw-paper/lean/BRW/Algebra.lean) from the sibling paper. The script writes their object files to a temporary directory.

For correlation $a$ and threshold ratio $\gamma$, `gaussian_parameters` uses the two papers' actual definitions. Set $u=\sqrt{\rho_u}$ and $q=\sqrt{\rho_q}$. It proves $L=J$, $JA^2=1$, $JB^2=\gamma^2$ and Gaussian joint rate one at the normalized thresholds $A,B$. This holds at both endpoints as well as in the interior. All default proofs build independently of the comparison.
