# Observable cluster composition for the PDP

This note develops a corrected version of the latent-cluster idea. It is kept
separate from the manuscript.

## Model

Let `W` be a finite set of observable cluster labels. A point `u` and a query
`q` carry labels `ell_U(u)` and `ell_Q(q)` in `W`. For each label `w`, let
`P_U,w`, `P_Q,w`, and `P_close,w` be distributions with the indicated
marginals. The background is query-independent. Conditional on label `w`, the
background point law is

```
P_far,w = P_U,w \otimes P_Q,w.
```

A close pair conditional on `w` has law `P_close,w`, and its two labels are
both `w`. The label distribution has probabilities `pi_w` bounded below by a
positive constant. The database is bucketed by `ell_U`, and the query routes
to the bucket indexed by `ell_Q(q)`.

The labels are part of the observations. This is the key assumption that is
missing from an arbitrary latent mixture decomposition.

## Observable cluster composition theorem

Assume that for every `w` there is a local query-oblivious index which, on
`N_w` points from `P_U,w`, solves the conditional PDP with exponents
`(rho_q,w, rho_u,w)` and failure probability `delta_n = o(1)`. Assume that the
bucket sizes satisfy `N_w = pi_w n + o(n)` uniformly over `w`.

Then the bucketed global index has

```
query time  sum_{w in R(q)} N_w^(rho_q,w + o(1))
space      sum_w N_w^(1 + rho_u,w + o(1)),
```

where `R(q)` is the set of buckets routed by the query. If exactly one bucket
is routed and the labels have constant probabilities, the worst-case exponents
are

```
rho_q = max_w rho_q,w,
rho_u = max_w rho_u,w.
```

### Proof

Preprocess each bucket with its local index. A query first computes its label
and invokes the corresponding local index. The close point is in that bucket
by assumption, so the local success guarantee applies. The space is the sum of
the local spaces. The query cost is the cost of the routed local index. Since
`W` is finite and each `pi_w` is bounded below, replacing `N_w` by `n` changes
only constant factors in the exponents.

If multiple buckets are routed, the query costs add and the exponent is the
maximum local exponent among the visited buckets. The same argument gives the
space exponent from the sum over all stored buckets.

The same proof survives approximate recovery. If the router misses the planted
cell with probability at most `epsilon_n` and the local index fails with
probability at most `delta_n`, then the global failure probability is at most
`epsilon_n + delta_n`. Thus a recoverable latent decomposition is useful when
both errors tend to zero without introducing a polynomial factor in the
complexity.

## Connection with the PDP rates

For a local marginal tilt pair `(T_Q,w,T_U,w)`, write

```
d_q,w = D(T_Q,w || P_Q,w),
d_u,w = D(T_U,w || P_U,w),
J_w    = J(P_close,w; a_w, b_w).
```

The independent-far PDP corollary gives the local choice

```
rho_q,w = (J_w - d_q,w) / d_u,w,
rho_u,w = (J_w - d_u,w) / d_u,w.
```

For a worst-case labelled model, the correct scalarized value is therefore

```
inf_{(T_w)_w} max_w [ alpha rho_q,w(T_w) + beta rho_u,w(T_w) ].
```

Because the choices are independent across labels, this equals

```
max_w inf_{T_w} [ alpha rho_q,w(T_w) + beta rho_u,w(T_w) ].
```

An average-case model with label distribution `pi` has a different objective.
It must weight the local costs by the query distribution. The minimum over
labels is appropriate only under an additional promise that every close pair
is guaranteed to route to one preselected easiest label.

## Why an arbitrary latent decomposition is insufficient

Suppose

```
P_far = sum_w pi_w P_U|w \otimes P_Q|w.
```

This identity does not imply that the database reveals `w`. For example,
`P_U|0 = P_U|1` makes the label invisible from the database even when
`P_Q|0` and `P_Q|1` are different. A data structure cannot bucket database
points by a label that preprocessing cannot observe or recover.

Every finite joint law is also a mixture of product laws by taking
`W = (U,Q)` and using point-mass conditionals. Therefore the existence of a
mixture-of-products representation alone cannot characterize algorithmic
data dependence.

## ALRW-style lifting condition

The useful generalization is an observable or recoverable decomposition lemma.
A preprocessing procedure should output a partition `Pi(M)` and a query router
with the following properties.

1. **Query obliviousness.** `Pi(M)` is computed without the query.
2. **Routing.** For every valid close pair, the router visits a cell containing
   the planted point, except with probability `epsilon_n`.
3. **Local pseudorandomness.** In every visited cell, far points satisfy the
   local independent-far assumptions needed by the PDP rate bound.
4. **Succinctness.** The partition description and filter evaluation costs are
   included in the space and query bounds.
5. **Uniformity.** The guarantees hold for every valid empirical-type instance,
   or for a stated high-probability random-instance class.

If these properties hold, the observable cluster theorem applies with the
routing overhead included explicitly. For example, if routing costs
`n^(kappa_q+o(1))` and partition construction costs
`n^(1+kappa_u+o(1))`, then the resulting exponents are bounded by

```
rho_q <= max(kappa_q, max_{w in R(q)} rho_q,w),
rho_u <= max(kappa_u, max_w rho_u,w).
```

This is the right place for an ALRW-style recursive clustering argument. The
latent variable `W` can be used as a proof device only after a recovery theorem
turns it into such a partition.

## Lower-bound direction

A matching lower bound would need a succinct data-dependent model. A plausible
route is to condition on the realized database, apply the hypercontractive
inequality to each cell, and prove an empirical-to-population transfer lemma
showing that the average cell collision rates concentrate. Without this
transfer and a description-complexity bound, a latent decomposition cannot give
an exact characterization.

## A concrete latent-to-observable recovery lemma

The latent formulation becomes algorithmically useful when the label can be
recovered from the high-dimensional point. Suppose that, conditional on
`W=w`, a database point has law `P_U,w^d`, and a query has law `P_Q,w^d`.
Let `C_U(w,w')` and `C_Q(w,w')` be the pairwise Chernoff informations between
these marginal laws, and assume

```
C_* = min_{w != w'} min(C_U(w,w'), C_Q(w,w')) > 0.
```

A maximum-likelihood label estimator then has error at most

```
(|W|-1) exp(-d C_*)
```

for each point or query, by the standard Chernoff bound. Consequently, if
`d C_* >= (1+eta) log n` for some fixed `eta > 0`, all `n` database labels and
the query label are simultaneously correct with probability `1-o(1)` by a
union bound. In that regime, the observable cluster theorem applies to the
latent mixture, up to an `o(1)` failure probability.

This gives a concrete sufficient condition for recovering `W`. It also shows
why the condition is substantive. If the conditional marginals overlap too
much, or if `d=o(log n)` while `C_*` is fixed, individual label recovery need
not be reliable. An ALRW-style global clustering argument would be needed in
that regime.

## What the NNS-anynorm construction adds

The paper in `NNS-anynorm/NNS-LogD-Paper` gives a useful abstract pattern for
turning an arbitrary finite dataset into an observable recursive decomposition.
At a node containing a set `S` of data points, a trial does one of two things.

* A sampled center exposes a dense ball. The ball is stored explicitly and the
  points in it are removed from the recursive remainder.
* Otherwise a data-dependent cut is proposed. The trial is accepted only when
  both children contain at least a fixed fraction `beta` of `S`.

The same random center is used for the dense-ball test and for the proposed
cut. This joint test is important. Conditioning first on the failure of the
ball test would bias the center distribution and invalidate the random-center
argument used to prove that a balanced cut exists.

The following abstract lemma isolates the part that can be reused for PDP.

### Balanced-stable tree lemma

Assume that every non-singleton set `S` has a randomized accepted trial with
the following properties.

1. A cut trial has children of size at most `(1-beta)|S|`.
2. A ball trial has a query test that returns a valid answer whenever the
   planted point lies in the removed ball.
3. Conditional on the trial being accepted, a close pair `(u,q)` is separated
   by a cut with probability at most `eta`.
4. The cut and ball tests can be evaluated from the stored node description
   and the query, without consulting the rest of the dataset.

Then one independent recursive tree succeeds on a fixed close pair with
probability at least `n^{-epsilon}`, where any

```
epsilon <= log(1-eta) / log(1-beta)
```

is valid. In particular, `epsilon = (1+o(1)) eta/beta` when both parameters
are small. The proof is induction on `|S|`. A successful trial either answers
the query or preserves the planted point in a child of size at most
`(1-beta)|S|`. Thus

```
p(S) >= (1-eta) p((1-beta)|S|) >= |S|^(-epsilon).
```

Repeating `O(n^epsilon)` independent trees gives constant success probability.
One tree has depth `O(log n)`. If each node stores `O(1)` words and the point
lists are charged once per node, its space is `O(n)` and its query follows
`O(log n)` nodes. This is a genuine query-oblivious decomposition for every
dataset satisfying the four hypotheses.

The NNS-anynorm paper verifies these hypotheses for normed near-neighbor
search. Its odd map supplies the close-pair stability, its random-center
identity supplies balanced separation in the absence of a dense ball, and the
joint test preserves the required sampling distribution. This does not give a
decomposition for an arbitrary PDP instance. A PDP analogue would need a
replacement for the odd-map separation estimate.

There is a second obstruction specific to PDP. A ball node is safe in metric
NNS because `u` and `q` being close to the sampled center implies that the
center is a valid approximate answer by the triangle inequality. An arbitrary
close law has no such transitivity. A dense subset of database points can be
useful for balancing a partition, yet none of those points need be valid for a
particular query. Any PDP tree theorem therefore needs an explicit safe-ball
condition, or it must forbid ball nodes and prove balanced cuts at every node.

One possible PDP replacement for the odd map is a pair of data-dependent
feature maps

```
Phi_S : U^d -> H,       Psi_S : Q^d -> H,
```

into a Hilbert space, with three uniform properties. Their norms are bounded,
close pairs have small expected feature distance, and every non-dense dataset
cell has a constant average pairwise distance under `Phi_S`. A random shifted
hyperplane in `H` then gives a balanced cut with constant probability, while
the close-pair separation probability is controlled by the feature distance.
This is exactly the role played by the odd map in NNS-anynorm. The missing PDP
lemma is to construct such maps from `P_close` and to specify what certificate
replaces the metric safe-ball condition when a cell is feature-dense.

For finite alphabets there is a canonical population candidate. Write the
likelihood-ratio matrix

```
K(u,q) = P_close(u,q) / (P_U(u) P_Q(q)).
```

An SVD `K = sum_j sigma_j f_j tensor g_j` yields Hilbert features
`Phi(u) = (sqrt(sigma_j) f_j(u))_j` and
`Psi(q) = (sqrt(sigma_j) g_j(q))_j` with
`<Phi(u),Psi(q)> = K(u,q)`. This factorization is observable and tensorizes
across coordinates. It does not by itself give a tree theorem. One still needs
uniform norm bounds and a way to turn large average feature energy into a
balanced cut, together with a safe answer when the energy is concentrated in a
dense cell. It is a promising replacement for the geometric odd map because
it is defined directly from `P_close`.

## A proved lower bound under an explicit anti-overfitting condition

### Finite-class theorem

The lower-bound route can be made rigorous for a restricted form of
succinctness. Let `P_c` be a close law on `Q x U`, with marginals `P_Q` and
`P_U`, and suppose that for some `r,s > 1`,

```
P_c(B x A) <= P_Q(B)^(1/r) P_U(A)^(1/s)
```

for all measurable query sets `B` and data sets `A`. Write
`delta = 1/r + 1/s - 1`. The nontrivial case is `delta >= 0`. When
`delta <= 0`, the resulting lower bound has a nonpositive right-hand side.

After seeing an iid database `M`, let an index produce cells `A_i(M)` and
query regions `B_i(M)`. Assume the data cells belong to a fixed class
`A_n` with `log |A_n| = n^{o(1)}`. Assume further that, with high probability,

```
m + sum_i |M intersect A_i(M)| <= n^(1+rho_u+o(1)),
sum_i P_Q(B_i(M)) (1 + |M intersect A_i(M)|)
    <= n^(rho_q+o(1)),
sum_i P_c(B_i(M) x A_i(M)) >= c_0
```

for a constant `c_0 > 0`. The first assumption is the usual list-of-points
space bound. The finite-class condition is a concrete anti-overfitting
version of succinctness.

### Population transfer

Relative Chernoff bounds and a union bound over `A_n` give, uniformly for
`A in A_n`,

```
P_U(A) <= 2 |M intersect A|/n + n^(-1+o(1)).
```

Summing over the `m` cells and using `m <= n^(1+rho_u+o(1))` yields

```
sum_i P_U(A_i(M)) <= n^(rho_u+o(1)).
```

This is the missing empirical-to-population step. It fails for an unrestricted
data-dependent family because the cells can be chosen after seeing `M`.

### Hypercontractive consequence

Set `a_i = P_U(A_i(M))` and `b_i = P_Q(B_i(M))`. Hypercontractivity and
the independent-far occupancy term give

```
c_0 <= sum_i a_i^(1/s) b_i^(1/r)
    =  sum_i (a_i b_i)^delta a_i^(1/r') b_i^(1/s')
    <= (sum_i a_i b_i)^delta
       (sum_i a_i)^(1/r') (sum_i b_i)^(1/s').
```

On the transfer event, the query-time bound implies both `sum_i b_i` and the
population list-scan term. If `tau = n^(-1+o(1))`, then

```
n sum_i a_i b_i
  <= 2 sum_i b_i |M intersect A_i| + n tau sum_i b_i
  <= n^(rho_q+o(1)).
```

Consequently

```
sum_i b_i <= n^(rho_q+o(1)),
sum_i a_i b_i <= n^(rho_q-1+o(1)).
```

Substituting these bounds and the population transfer estimate gives the
rigorous trade-off

```
rho_q/r + rho_u/r' >= 1/r + 1/s - 1,
```

where `r' = r/(r-1)`. This proves that a finite-class, query-oblivious
data-dependent decomposition cannot beat the population hypercontractive
bound in this region.

The manuscript currently writes `s'` in the space coefficient. The standard
list-of-points lemma uses `r'` when `r` is the query-side exponent and `s` is
the data-side exponent. This is also what the direct calculation gives. Writing
`δ = 1/r + 1/s - 1` and factoring

```
a_i^(1/s) b_i^(1/r)
  = (a_i b_i)^delta a_i^(1/r') b_i^(1/s')
```

then applying Holder to the independent-far occupancy term
`sum_i a_i b_i` yields

```
rho_q/r + rho_u/r' >= delta.
```

Here `r'=r/(r-1)` and `s'=s/(s-1)`.

This is the form stated in the general random-instance list-of-points lemma
of Ahle's later exposition. Thus the `s'` in the current appendix appears to
be a notation error unless `r` and `s` are intentionally defined with a
different coordinate order. The finite-class or max-information transfer
argument extends the standard `r'` inequality to adaptive structural cells.

There is a more adaptive alternative to the finite-class assumption. If the
random index description `Z = Pi(M)` has symmetric max-information
`I_infty^sym(Z;M) = o(log n)`, then any occupancy event for a cell changes by
only an `n^{o(1)}` factor after conditioning on `Z`. A union bound over the
cells stored by the index then gives the same population-transfer estimate.
This is the information-theoretic form of anti-overfitting. It is closer to an
ALRW model than a fixed finite cell family, although ordinary mutual
information is too weak for the multiplicative estimates required here.

More explicitly, fix an index description `z` and draw an independent ghost
database `M'`. Relative Chernoff bounds apply to the finitely many cells in
`z`, even when those cells were chosen by an arbitrary algorithm. If the
index's symmetric max-information is `o(log n)`, the probability of the same
uniform-transfer event for the actual pair `(M,Z)` is at most an
`n^{o(1)}` multiple of the ghost probability. Thus max-information replaces
the finite-class union bound without restricting the geometry of the cells.
The preceding hypercontractive trade-off therefore remains valid under this
max-information condition.

Here `Z` must mean the structural description of the cells and query filters,
while the point lists `M intersect A_i(Z)` are treated as the data-dependent
payload. Including all payload bits in `Z` would make the information budget
linear in `n` and would no longer express succinctness.

The NNS-anynorm tree intentionally chooses centers from the realized dataset,
so its structural description carries substantial information about `M`. It is
therefore outside this max-information lower-bound regime. That is consistent
with its ability to exploit worst-case geometric structure.

A simpler model with the same transfer property is sample splitting. Build the
structural partition from an independent pilot sample and store a fresh iid
sample in the resulting cells. Conditional on the partition, the stored sample
is independent, so the population mass estimate is unconditional. This model
is weaker than ALRW because it spends samples on learning the partition, but it
can serve as a first formal test of the PDP lower-bound calculation.

### Formal theorem

The preceding argument can be packaged as follows. Fix `r,s > 1` and write
`delta = 1/r + 1/s - 1`. Let `Z` be the structural part of a randomized index and let
`A_i(Z), B_i(Z)` be its data and query regions. Suppose that, with probability
`1-o(1)` over the random instance and index,

```
m(Z) <= n^(1+rho_u+o(1)),
sum_i |M intersect A_i(Z)| <= n^(1+rho_u+o(1)),
sum_i P_Q(B_i(Z)) (1 + |M intersect A_i(Z)|)
    <= n^(rho_q+o(1)),
sum_i P_close(B_i(Z) x A_i(Z)) >= c_0.
```

Assume also that `I_infty^sym(Z;M)=o(log n)` and that the cells are evaluated
from `Z` without using the query. Then every such index satisfies

```
rho_q/r + rho_u/r' >= 1/r + 1/s - 1,
```

where `r'=r/(r-1)`.

The proof is the ghost-database transfer above followed by Holder. On the
transfer event set
`a_i=P_U(A_i(Z))` and `b_i=P_Q(B_i(Z))`. Then

```
c_0 <= sum_i P_close(B_i x A_i)
    <= sum_i a_i^(1/s) b_i^(1/r)
    =  sum_i (a_i b_i)^delta a_i^(1/r') b_i^(1/s')
    <= (sum_i a_i b_i)^delta
       (sum_i a_i)^(1/r') (sum_i b_i)^(1/s').
```

The transfer estimate gives `sum_i a_i <= n^(rho_u+o(1))`. The query-time
bound and the transfer inequality give `sum_i b_i <= n^(rho_q+o(1))` and
`sum_i a_i b_i <= n^(rho_q-1+o(1))`. Substitution makes the right-hand side

```
n^(rho_q/r + rho_u/r' - delta + o(1)).
```

Since it is bounded below by the constant `c_0`, the exponent is nonnegative,
which proves the claim. This is a complete lower bound against the stated
succinct data-dependent model. It is the standard random-instance
list-of-points inequality with the query-side conjugate `r'`.

In the symmetric case `r=s`, this also coincides numerically with the
manuscript's displayed inequality because `r'=s'`. In the asymmetric case, the
manuscript should use `r'` under the present coordinate convention, or else
rename the hypercontractive exponents consistently.

The transfer proof is short. For fixed `z`, let `E_z` be the event that every
cell in `z` satisfies

```
P_U(A_i(z)) <= 2 |M intersect A_i(z)|/n + tau.
```

For a ghost database `M'` independent of `z`, Chernoff plus a union bound gives
`Pr[E_z^c] <= m(z) exp(-n tau/3)`. If `m(z) <= n^{O(1)}` and
`tau = C log(n)/n`, this is `n^{-Omega(1)}` uniformly in `z`. Symmetric
max-information multiplies this probability by at most `exp(o(log n))`, so
the same event holds for the actual adaptive pair `(M,Z)` with probability
`1-o(1)`. Summing over cells gives the required population mass bound.

## Consequence for the research direction

The NNS-anynorm construction supports a conditional positive theorem. Whenever
a PDP admits a balanced-stable trial with a succinct node description, an
ALRW-style recoverable decomposition follows by the tree lemma. The
hypercontractive lower-bound route supports a conditional negative theorem.
Whenever the adaptive cells come from a class with uniform relative
concentration, data dependence cannot improve the population exponent beyond
the corresponding hypercontractive trade-off.

Neither hypothesis is automatic for the full PDP definition. The first is a
geometric stability statement. The second is an anti-overfitting statement.
This identifies the precise gap between the latent mixture proposal and an
ALRW theorem: one must prove either a balanced-stable decomposition lemma or a
uniform transfer lemma for the chosen succinct index model.

The repository also contains a Lean formalization of the resulting tree
algorithm. Its correctness theorem has a useful shape for our purposes. Build
is query-oblivious and randomized, Query uses no fresh randomness, every
returned point is sound for every legal query, and success is proved for each
fixed query. The theorem does not claim simultaneous success for all queries,
which is exactly the distinction needed when separating a random-instance
model from a worst-case empirical-type promise.

This also clarifies the status of the lower-bound goal. ALRW's list-of-points
theorem fixes the data cells before the random dataset is drawn. The paper
explicitly excludes data-dependent hashing from that model and conjectures
that the same bound should hold on random instances after extending the model.
The NNS-anynorm tree is a counterpoint for worst-case geometric search. It
adapts its cuts to the realized dataset and still obtains a strong guarantee.
Thus the plausible negative theorem is specifically a random-PDP theorem with
an anti-overfitting condition, rather than a universal lower bound against all
data-dependent partitions.

## Sources checked

* [NNS-anynorm, `NNS-LogD-Paper`](https://github.com/thesasho/NNS-anynorm/tree/main/NNS-LogD-Paper)
* [NNS-anynorm Lean verification README](https://github.com/thesasho/NNS-anynorm/blob/main/lean/README.md)
* [ALRW, Optimal Hashing-based Time-Space Trade-offs](https://www.mit.edu/~andoni/papers/tradeoffs-full.pdf)
* [General random-instance list-of-points lemma](https://di.ku.dk/english/research/phd/phd-theses/2023/Jakob_B_k_Tejs_Houen_PhD_Thesis.pdf#page=248)

## Comparison with Gemini's upper-bound write-up

Gemini's document contains two substantial improvements over the earlier
observable-cluster note.

* The constant-step recursive tree gives a plausible route to reducing the
  data-independent filter construction to `d = O(log n)`. Its accounting of
  inspected coordinates and lazy child allocation is compatible with the
  finite-alphabet worst-case type model, provided the uniform finite-block
  Cramér estimates are written out.
* Mixing two coordinate buckets produces a convex combination of local rate
  points. If bucket `j` uses update divergence `d_{u,j}`, a fraction `lambda`
  of coordinates gives

  ```
  rho_q = [lambda d_{u,1} rho_{q,1} + (1-lambda) d_{u,2} rho_{q,2}]
          / [lambda d_{u,1} + (1-lambda) d_{u,2}],
  ```

  and the same formula for `rho_u`. Since `lambda` is adjustable, this can
  realize the ordinary convex hull when both update divergences are bounded
  away from zero. This is stronger than the single-bucket maximum rule in the
  first version of this note.

The main remaining issue is the passage from a latent decomposition `W` to
the coordinate buckets used by the tree. Injectivity of
`w -> P_{U|W=w}` is an identifiability property of the population law. It does
not imply that an arbitrary empirical-type database exposes the latent labels
coordinate by coordinate. A worst-case database can have the same empirical
marginal at every coordinate while the promised close pair admits a
population mixture decomposition with several distinct conditional
U-marginals. The KL tree can still peel dense subsets of points, but the write-
up needs a lemma showing that the peeled coordinate profiles correspond to the
same `W` buckets used in the convex-hull rate calculation.

The Jensen argument for merging states with identical `U`-marginals is valid
for the hypercontractive regions. The further claim about the regions
`A(P)` requires an explicit dual characterization of `A(P)` by those regions.
That characterization is not proved in the write-up, so the
U-identifiability equivalence is currently a proof gap at the rate-region
level.

The compactness lemma also needs boundary hypotheses. A uniform positive
`d_min` does not follow for targets on the zero-update boundary, and
conditional components can approach zero-probability faces. The statement can
be repaired by treating `rho_u = 0` separately or by adding a uniform interior
assumption.

Finally, the numerical checks validate the Bregman identity, a few finite
alphabet optimizations, and a clustered toy dataset. They do not test the
universal worst-case empirical-type guarantee or the latent-to-observable
bucket lemma. Thus the write-up is a strong upper-bound program, while the
full data-dependent theorem still needs that bridge.
