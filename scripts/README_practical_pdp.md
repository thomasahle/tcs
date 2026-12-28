# Practical PDP Filter Design, 1-Point $\ell_2^2$-Ball Peeling, and Feature-Space Peeling

This directory contains a practical finite-alphabet solver and data-dependent
peeling indices implementing the compact-type PDP upper bounds from
`dnns.tex`:

- `practical_pdp_solver.py` — data-independent single-filter optimizer
  (`PracticalPDPSolver`) and multi-bucket independent-far filter designer
  (`DataDependentPDPSolver`), plus Gauss–Legendre bivariate-Gaussian discretizers with exact marginal normalization (`gaussian_grid`, `gaussian_quantile_grid`) and Sinkhorn raking (`balance_joint`).
- `kl_ball_peeling.py` — end-to-end upgraded data-dependent peeling indices matching Appendices F–G of `dnns.tex`:
  - `KLBallPeelingIndex` (`thm:kl-peeling`): 1-point Hilbert $\ell_2^2$-ball peeling (`lem:hilbert-peeling`) + exact $O(|\mathcal{U}|\log|\mathcal{U}|)$ $M$-capped relative entropy KKT solver (`lem:capped-kl`) + universal $M_{\mathrm{eff}}$-capped Sanov-$U$ / uncapped Sanov-$Q$ KL filters (Equation `eq:routing-rule`, requiring no log-tilt grids and handling inverted or asymmetric $|\mathcal{U}| \ne |\mathcal{Q}|$ channels), alongside tuned `local_close_fn` mode and legacy multi-sample KL-ball peeling (`peel_geometry="kl_msample"`).
  - `FeatureSpacePeelingIndex` (`thm:feature-peeling`, `lem:explicit-second-order-tilts`, `cor:quantized-alrw-poly`): dimension-free 1D feature-space peeling on arbitrary bounded observables $f(u), g(q) \in [-B, B]^d$ (zero dependence on $|\mathcal{U}|$ or $|\mathcal{Q}|$, supporting continuous real-valued data and $B$-bin quantized Gaussians).
  - `DataIndependentLSFIndex`: matching data-independent branching-tree LSF baseline.
- `tests/test_kl_peeling.py` — `pytest` unit and integration suite verifying `lem:capped-kl`, `lem:hilbert-peeling`, `lem:explicit-second-order-tilts`, `thm:kl-peeling`, `thm:feature-peeling`, and `cor:quantized-alrw-poly`.

---

## Formulation

### 1. Data-independent single-filter design (`PracticalPDPSolver`)

Given finite close and far scenario tables $\mathcal{P}_{\mathrm{close}}, \mathcal{P}_{\mathrm{far}} \subseteq \Delta(\mathcal{U} \times \mathcal{Q})$ sharing common full-support marginals $(P_U, P_Q)$ (enforced within `1e-8`; use `balance_joint` to align noisy empirical tables), `PracticalPDPSolver` searches over bounded full-support marginal exponential tilts

$$
T_U(u) \propto P_U(u) e^{\theta_U(u)}, \qquad
T_Q(q) \propto P_Q(q) e^{\theta_Q(q)}, \qquad
\|\theta\|_\infty \le \texttt{max\_theta}.
$$

For each scenario $P$, it evaluates the two-dimensional concave Chernoff rate

$$
J(P; a, b) = \sup_{\lambda_q, \lambda_u \ge 0}
\left\{
\lambda_q d_q + \lambda_u d_u -
\log \mathbb{E}_P\big[a(Q)^{\lambda_q} b(U)^{\lambda_u}\big]
\right\},
$$

where $a = T_Q / P_Q$, $b = T_U / P_U$, $d_q = D(T_Q \| P_Q)$, and
$d_u = D(T_U \| P_U)$. Setting $J_{\mathrm{close}} = \max_{P \in \mathcal{P}_{\mathrm{close}}} J(P)$ and $J_{\mathrm{far}} = \min_{P \in \mathcal{P}_{\mathrm{far}}} J(P)$, the outer problem minimizes $w_q \rho_q + w_u \rho_u$ with $\rho_q = (J_{\mathrm{close}} - d_q)/(J_{\mathrm{far}} - d_q)$ and $\rho_u = (J_{\mathrm{close}} - d_u)/(J_{\mathrm{far}} - d_q)$ subject to $\Delta = J_{\mathrm{far}} - d_q > \texttt{separation\_margin}$ and $J_{\mathrm{far}} - J_{\mathrm{close}} > \texttt{separation\_margin}$.

**Optimization and certification details:**
- **Inner solver:** Active-set 2D damped Newton using the exact $2 \times 2$ covariance Hessian and rank-1 diagonal BLAS scaling (with overflow-safe log-domain fallback and exact preservation of zero entries in sparse tables). Independent product far laws $P_U \otimes P_Q$ use $J(P_U \otimes P_Q) = d_q + d_u$.
- **Outer solver:** Multi-start L-BFGS-B on the exact envelope gradient initialized from contrastive SVD and centered HGR singular vectors, with smooth log-sum-exp homotopy refinement at multi-scenario ties and conditional coordinate polish.
- **Two-sided primal–dual certificates (`certify`):** Constructs both a strictly feasible primal coupling $R \ll P$ for every close law (upper-bounding $J_{\mathrm{close}}$) and Chernoff dual multipliers for every far law (lower-bounding $J_{\mathrm{far}}$).

### 2. Upgraded 1-point $\ell_2^2$-ball peeling and universal Sanov filters (`KLBallPeelingIndex`)

When far laws are correlated ($J_{\mathrm{far}} < d_q + d_u$), `KLBallPeelingIndex` implements Theorem `thm:kl-peeling`:

1. **Case 1 (1-Point Hilbert $\ell_2^2$-Ball Peeling, `lem:hilbert-peeling`):** Each tree starts on the universal one-hot root sphere $w_0 = \mathrm{Unif}(\mathcal{U})^d$, $R_0 = 1 - 1/|\mathcal{U}|$ in $\mathcal{H}_{\mathcal{U},d} = (\mathbb{R}^{\mathcal{U}})^d$. Each trial of `find_dense_l2_ball` draws a *single* random pivot $u^* \in S$ (eliminating multi-sample $\beta^{-m}$ blowups and Laplace smoothing), forms the convex update $\hat{w} = (1 - \eta)w + \eta\delta_{u^*} \in \Delta(\mathcal{U})^d$, evaluates $R_2(u, \hat{w})$ across all trials via vectorized BLAS, and refines winning dense balls to their exact empirical centroid $\bar{P}_C \in \Delta(\mathcal{U})^d$.
2. **Case 2 (Exact Centroid Buckets & Universal Sanov KL Filters, `lem:capped-kl`, `thm:kl-peeling`):** Coordinate marginals $w_1, \dots, w_d$ are grouped into $\ell_1$-buckets $I_1, \dots, I_K$ with exact bucket centroids $\bar{w}_k = \frac{1}{|I_k|}\sum_{i\in I_k} w_i$, and marginal outliers $S_{\mathrm{out}}$ are split off. On the clean subset $M''$:
   - In **universal mode** (`local_close_fn=None`, `universal_mode="sanov"`, default), buckets are formed by $M_{\mathrm{eff}}$-capped Sanov-$U$ relative entropy $D(\widehat{U}_{S_j} \| \bar{w}_k)^{(M_{\mathrm{eff}})} \ge \tau_u$ via `capped_kl_divergence` / `capped_kl_batch` (exact $O(|\mathcal{U}|\log|\mathcal{U}|)$ KKT breakpoint solver with subtree caching, and exact vectorized closed form for binary $|\mathcal{U}| = 2$). Queries compute $Q^{(k)} = \widehat{P}_{q|I_k}$ and route via uncapped Sanov-$Q$ divergence $D(\widehat{Q}_{S_j} \| Q^{(k)}) \ge \tau_q$ (Equation `eq:routing-rule`), needing zero update/query log-tilt grids and working natively on inverted ($Q = 1 - U$) and asymmetric ($|\mathcal{U}| \ne |\mathcal{Q}|$) channels.
   - In **tuned mode** (`local_close_fn` provided), `DataDependentPDPSolver` synthesizes optimal 1- or 2-bucket independent-far AND-filters with deterministic bucket-size capping.

### 3. Dimension-free 1D feature-space peeling (`FeatureSpacePeelingIndex`)

For bounded-observable correlation problems ($f(u), g(q) \in [-B, B]^d$) over arbitrary—possibly infinite or continuous—alphabets, `FeatureSpacePeelingIndex` implements Theorem `thm:feature-peeling`:
- Runs 1-point $\ell_2^2$-ball peeling (`find_dense_l2_ball_1d`) directly in $\mathcal{H}_{1,d} = \mathbb{R}^d$ on $\Phi(u)_i = f(u_i)/B \in [-1, 1]$ with root $w_0 = 0, R_0 = 1$.
- Replaces the simplex net on $\Delta(\mathcal{U})$ with a 1D interval grid on $[-1, 1]$ and exact centroids $\bar{w}_k$, building affine update tilts $\hat{b}(x) = 1 \pm \hat{\alpha}_u(f(x) - B\bar{w}_k) \in [\frac12, \frac32]$ and standardized query tilts $\hat{a}(q_i) = 1 \pm \hat{\alpha}_q \tilde{g}_k(q_i) \in [\frac12, \frac32]$ modeled on `lem:explicit-second-order-tilts` (also exposed via `explicit_second_order_tilt`).

---

## Dependencies & Reproducible Runs

Requires Python 3.9+ with `numpy`, `scipy`, and (for unit tests) `pytest` (`scripts/requirements.txt`). Run from the repository root:

```bash
python3 -m pytest scripts/tests/
python3 scripts/validate_practical_pdp_solver.py
python3 scripts/benchmark_practical_pdp_solver.py
```

- `pytest scripts/tests/` runs the full unit and integration suite in `scripts/tests/test_kl_peeling.py` (exact KKT vs. SLSQP including $\nu = 0$ saturation and zero-support edge cases, Hilbert/Bregman parallel-axis identities, `lem:explicit-second-order-tilts`, 1-point $\ell_2^2$ + Universal Sanov on binary/inverted/asymmetric $4\times 3$ datasets, `cor:quantized-alrw-poly` bin bounds, and continuous `FeatureSpacePeelingIndex`).
- `validate_practical_pdp_solver.py` runs checks `[1]`–`[8]` covering both the data-independent solver and all upgraded peeling components.
- `benchmark_practical_pdp_solver.py` writes data-independent results to `scripts/data/practical_pdp_benchmark.csv` and prints the data-dependent peeling benchmark table (binary tuned, binary universal Sanov, DI-LSF baseline, asymmetric $4\times 3$ universal Sanov, and continuous 1D feature-space peeling).

---

## Scope & Limitations

- The outer tilt optimization in `PracticalPDPSolver` is a nonconvex local search; `certified_objective` certifies the *returned* tilt's true PDP exponents via primal–dual bounds, without claiming global optimality over all tilts.
- `KLBallPeelingIndex` and `FeatureSpacePeelingIndex` use practical finite-sample empirical quantile calibration on a small pilot probe rather than enumerating the full asymptotic parameter grids of `thm:kl-peeling` / `thm:feature-peeling`.
- As in any practical LSF forest without a global hard node cap, overlapping filter branches create space expansion (`tree_stats()["space_expansion"]`), and recall/candidate-check counts depend on the finite dimension $d$, number of trees, and `gamma_0`.
- Candidate-check reduction is an algorithmic metric rather than a Python wall-clock speedup guarantee over vectorized brute force on small $n$.
