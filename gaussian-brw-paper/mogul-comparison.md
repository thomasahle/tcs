# Comparison with the Mogul notes

This document compares `gaussian-brw-paper/paper.tex` with the Mogul notes in
`thomasahle/notes/mogul`, especially `sections/codex/branching.tex`,
`random_walk.tex`, and `applications.tex`.

## Short conclusion

The Mogul notes contain the more general formulation. They prove a generic
prefix-reporting theorem for a planted-distribution problem, and then recover
the Gaussian spherical trade-off as a specialization. The paper is a shorter
specialization to Gaussian spherical filters. Its displayed exponent algebra
agrees with the Gaussian specialization in the notes.

The important technical difference is the treatment of critical survival. The
original paper used a zero-slack one-sided barrier and isolated a bivariate
survival statement as an assumption. Mogul uses a two-sided tube of width
`Theta(k^{1/3})` for fixed Gaussian parameters and proves survival by a direct
first/second-moment argument. The paper has now been rewritten to use the
corresponding slackened traversal and to include that proof. The traversal uses
the Mogul slack thresholds

\[
  S_v \ge |v|t-w_k
\]

and charges the resulting endpoint tail factor `exp(O(w_k))`. This preserves
the `exp(O(k^{1/3}))` overhead. The resulting exact-correlation planted spherical
theorem is unconditional. The dense-cluster recursion needed for a fully
arbitrary Euclidean ANN structure remains a separate issue, as does extending
the theorem uniformly from correlation exactly `s` to every correlation at least
`s`.

## Correspondence of notation

| Mogul notes | Paper | Meaning |
| --- | --- | --- |
| `P_c`, `P_f` | close and far Gaussian pair | planted and background score laws |
| `d_q`, `d_u` | `b^2 log B`, `a^2 log B` | one-coordinate large-deviation rates per tree level |
| `J_c` | `J_s(a,b) log B` | close two-coordinate rate per level |
| `J_f` | `(a^2+b^2) log B` for independent far scores | far two-coordinate rate per level |
| `N_m <= exp(m J_c) < 2N_m` | `B^m` with `J_s(a,b)=1` | critical branching calibration |
| `E_k` | `O(k^{1/3})` for fixed parameters | tube and repetition overhead |
| `rho_q` | `Q` | query exponent |
| `rho_u` | `U` | update exponent |

For a Gaussian filter seed `g`, the score pair has covariance
`Sigma_theta = [[1,theta],[theta,1]]`. With thresholds
`t_q=a sqrt(2 log B)` and `t_u=b sqrt(2 log B)`, the close rate is

\[
 I_s = \frac{a^2+b^2-2sab}{1-s^2}\log B
     = J_s(a,b)\log B.
\]

Thus `J_s(a,b)=1` is exactly the critical condition `J_c=log B`. The
one-coordinate rates are `d_q=b^2 log B` and `d_u=a^2 log B` if the paper's
letters are assigned query/data in the corresponding way. The Mogul formulas

\[
 \rho_q=\frac{J_c-d_q}{J_f-d_q},\qquad
 \rho_u=\frac{J_c-d_u}{J_f-d_q}
\]

reduce to the paper's equations after dividing all rates by `log B`.

## What Mogul adds

### A generic data-structure theorem

The Mogul theorem is stated for arbitrary score maps and joint close/far laws.
It requires three one-path tail bounds and a close-pair tube-survival bound. A
constant-branching tree reports all valid prefixes by scanning the children of
each live prefix. The theorem gives

\[
 T=(B_k+1)n^{\rho_q}e^{O(E_k)}\operatorname{poly}(k),
 \qquad
 S=n^{1+\rho_u}e^{O(E_k)}\operatorname{poly}(k).
\]

This makes clear that the branching construction is a prefix-reporting
primitive, rather than a complete Euclidean data structure by itself.

### A direct second-moment survival argument

For a tube survivor count `Z_k`, the notes establish the following pattern.

\[
 \mathbb E Z_k \ge e^{-O(E_k)},
 \qquad
 \mathbb E Z_k^2 \le k e^{O(E_k)}.
\]

The first estimate comes from exponential tilting and the centered Gaussian
walk tube bound. For the second estimate, split ordered pairs of leaves by the
depth `i` of their lowest common ancestor. There are at most
`N_k^2/N_i` such pairs. A uniform continuation bound from every point in the
tube gives a contribution `e^{O(E_k)}` per depth, so summing over `k` depths
and applying Paley--Zygmund yields

\[
 \Pr[Z_k>0] \ge k^{-1}e^{-O(E_k)}.
\]

For Gaussian increments the centered-walk lemma in `random_walk.tex` gives
`E_k=O(k^{1/3})` for fixed score parameters. This is the clean replacement for
the paper's informal spine/cone motivation, provided the traversal is written
with the same tube slack.

## The slack mismatch that must be fixed in a merge

The original version of the paper defined an active node using

\[
 S_v \ge \frac{|v|}{k}z,
\]

with no additive slack. A two-sided tube around the tilted drift only implies

\[
 S_v \ge \frac{|v|}{k}z - \frac{w_k}{\sqrt{k}}.
\]

Therefore the tube theorem could not be cited as a proof of the original
zero-slack assumption. The clean merge is to replace the barrier by the
slackened test

\[
 S_v \ge \frac{|v|}{k}z - \frac{w_k}{\sqrt{k}}.
\]

For a fixed path and depth `j`, lowering the threshold by `w_k/sqrt(k)` changes
the Gaussian tail by at most `exp(O(w_k))` after the usual Chernoff/Mills
calculation. The same factor applies to data incidences, query prefixes, and
far candidates. With `w_k=Theta(k^{1/3})`, it is exactly the existing
`exp(O(k^{1/3}))` overhead. The near-pair tube event is then a subset of the
slackened one-sided event, and the Mogul second-moment proof supplies constant
success after `k exp(O(k^{1/3}))` repetitions.

An alternative is to restate the paper's spherical theorem directly in the
Mogul tube language. That is conceptually cleaner, but it changes the routing
algorithm and should be reflected in the theorem statement rather than hidden
in a proof paragraph.

## What remains outside both documents

Neither document proves the full arbitrary-Euclidean, worst-case ALRW data
structure. The spherical or planted-distribution primitive assumes uniform
close/far score estimates. The standard dense-cluster recursion needs an
additional routing argument to reduce arbitrary Euclidean data to such
instances. The paper states this limitation explicitly. The Mogul notes also
describe the prefix primitive as a planted-distribution result and do not claim
that it removes dense clusters.

Consequently, the comparison supports the following precise claim:

> Mogul gives a more general and more rigorous Gaussian BRW/prefix-reporting
> analysis, including a direct second-moment proof of the stretched-exponential
> survival factor. The paper gives a shorter Gaussian spherical presentation.
> After adding the Mogul tube slack, the paper now proves the discrete survival
> estimate for the exact-correlation planted spherical Gaussian primitive. A complete
> arbitrary-Euclidean theorem still requires the separate recursion bookkeeping,
> and the larger-correlation extension is intentionally explicit.

It does **not** support a claim of polylogarithmic overhead or of a complete
arbitrary-Euclidean exact-ALRW data structure.
