#!/usr/bin/env python3
"""
Contour plot of the logboyd function over alpha and beta parameters.

This script generates a random probability matrix P using generate_matrix_with_constraints
and plots the logboyd function values across a grid of alpha and beta values.
"""

import torch
import numpy as np
import matplotlib
matplotlib.use("Agg")  # Set backend before importing pyplot
import matplotlib.pyplot as plt
import argparse
import time
import os
from tqdm import tqdm

from boyd import logboyd, boyd2, _epsilon_simplex_points
from frontier_plot import generate_matrix_with_constraints
from distributions import max_correlation, mutual_information
from pathlib import Path

PLOTS_DIR = Path(__file__).resolve().parent / "data" / "plots"
# Certified method disabled: not imported


def chi_squared_mutual_info(P, eps=1e-12):
    """
    Compute χ² mutual information: I_χ²(X;Y) = E[L²] - 1
    where L(x,y) = P(x,y)/(P_X(x)P_Y(y)) is the likelihood ratio.
    """
    P_X = P.sum(dim=1)
    P_Y = P.sum(dim=0)
    P_prod = torch.outer(P_X, P_Y)

    # Likelihood ratio L = P / (P_X ⊗ P_Y)
    P_prod_safe = torch.clamp(P_prod, min=eps)
    L = P / P_prod_safe

    # I_χ² = E_{P_X⊗P_Y}[L²] - 1 = sum_{x,y} P_X(x)P_Y(y) L(x,y)² - 1
    #      = sum_{x,y} P(x,y)² / (P_X(x)P_Y(y)) - 1
    chi2_info = float(torch.sum(P**2 / P_prod_safe) - 1.0)
    return chi2_info


def spectral_spread(P, eps=1e-12):
    """
    Compute spectral spread: Σᵢ≥₃ σᵢ² / σ₂²

    The correlation matrix Q has entries Q_{xy} = P(x,y)/√(P_X(x)P_Y(y)).
    Its singular values are σ₁=1 ≥ σ₂ ≥ σ₃ ≥ ..., where σ₂ = ρ_m.

    Low spread (≪ 1): rank-two-like dependence, zero crossing near HC line
    High spread (≥ 1): diffuse spectrum, zero crossing near Hölder line α+β=1
    """
    P_X = P.sum(dim=1)
    P_Y = P.sum(dim=0)

    # Correlation matrix Q = P / √(P_X ⊗ P_Y)
    sqrt_PX = torch.clamp(P_X, min=eps).sqrt().unsqueeze(1)
    sqrt_PY = torch.clamp(P_Y, min=eps).sqrt().unsqueeze(0)
    Q = P / (sqrt_PX * sqrt_PY)

    # Compute singular values
    singular_values = torch.linalg.svdvals(Q)

    # σ₁ should be 1, σ₂ is ρ_m
    if len(singular_values) < 3:
        return 0.0  # No higher modes

    sigma2_sq = singular_values[1].item() ** 2
    if sigma2_sq < eps:
        return 0.0  # Essentially independent

    # Sum of squares of modes 3 and higher
    higher_modes_sq = torch.sum(singular_values[2:] ** 2).item()

    return higher_modes_sq / sigma2_sq


def logboyd_from_T(P, T, alpha, beta, eps=1e-12):
    """
    Compute D(T||P) - alpha*D(T_X||P_X) - beta*D(T_Y||P_Y) for given T and P.

    This evaluates the logboyd objective at a specific transport plan T.
    """
    P_X = P.sum(dim=1)
    P_Y = P.sum(dim=0)
    T_X = T.sum(dim=1)
    T_Y = T.sum(dim=0)

    # Clamp to avoid log(0)
    P_clamped = torch.clamp(P, min=eps)
    T_clamped = torch.clamp(T, min=eps)
    P_X_clamped = torch.clamp(P_X, min=eps)
    P_Y_clamped = torch.clamp(P_Y, min=eps)
    T_X_clamped = torch.clamp(T_X, min=eps)
    T_Y_clamped = torch.clamp(T_Y, min=eps)

    # D(T||P)
    D_TP = torch.sum(T_clamped * torch.log(T_clamped / P_clamped))

    # D(T_X||P_X)
    D_TX_PX = torch.sum(T_X_clamped * torch.log(T_X_clamped / P_X_clamped))

    # D(T_Y||P_Y)
    D_TY_PY = torch.sum(T_Y_clamped * torch.log(T_Y_clamped / P_Y_clamped))

    return float(D_TP - alpha * D_TX_PX - beta * D_TY_PY)


def compute_hc_boundary_logboyd_bisect(
    P,
    n_directions: int = 50,
    threshold: float = -1e-4,
    logboyd_tol: float = 1e-5,
    max_bisect_iter: int = 30,
    iterations: int = 20,
    batch_size: int = 100,
    init: str = 'random',
    seed: int | None = 0,
):
    """
    Compute the hypercontractivity boundary in (alpha, beta) via binary search with logboyd.

    The HC boundary is where logboyd transitions from ≈0 (inside) to negative (outside).
    We search directly in (alpha, beta) space along radial directions.

    Args:
        P: probability matrix
        n_directions: number of angular directions to sample
        threshold: logboyd value at boundary (typically -1e-4 to -1e-5)
        logboyd_tol: tolerance for logboyd ≈ threshold
        max_bisect_iter: maximum binary search iterations

    Returns:
        alpha_band: array of alpha values on the HC boundary
        beta_band: array of beta values on the HC boundary
    """
    alpha_band = []
    beta_band = []
    total_iters = 0

    thetas = np.linspace(0.02, np.pi/2 - 0.02, n_directions)

    # Precompute a reusable initialization for g
    y_size = P.shape[1]
    if init == 'random':
        rng = torch.Generator().manual_seed(0 if seed is None else seed)
        g_init = torch.randn(batch_size, y_size, dtype=torch.float64, generator=rng)
        g_init = torch.log_softmax(g_init, dim=1)
    else:
        eps_net = _epsilon_simplex_points(y_size, batch_size)
        g_init = torch.log(torch.clamp(eps_net, min=1e-300))
        g_init = g_init - torch.logsumexp(g_init, dim=1, keepdim=True)

    # Max-correlation envelope (brown curve) for right bracket
    rho_m = float(max_correlation(P))
    rho2 = rho_m * rho_m

    def beta_rho(alpha: float) -> float:
        # β = (1-α)/(1-α + α ρ^2)
        denom = (1.0 - alpha) + alpha * rho2
        return (1.0 - alpha) / denom if denom > 1e-18 else np.nan

    for theta in tqdm(thetas, desc=f"HC boundary (bisect, init={init})"):
        alpha_dir = np.cos(theta)
        beta_dir = np.sin(theta)

        # Binary search in (α, β) space along the ray direction
        # α, β ∈ [0, 1], with α = 1/r, β = 1/s
        # Smaller α, β (larger r, s) → inside HC region, logboyd ≈ 0
        # Larger α, β (smaller r, s) → outside HC region, logboyd more negative

        # Bracket between alpha+beta=1 (left) and max-corr envelope (right)
        # Left: (alpha_dir + beta_dir) * t = 1
        t_left = 1.0 / max(1e-12, (alpha_dir + beta_dir))
        # Right: solve beta_dir * t = beta_rho(alpha_dir * t)
        # Limit t by domain (alpha,beta) <= 1 - eps
        eps = 1e-9
        t_hi_bound = min((1.0 - eps) / max(alpha_dir, eps), (1.0 - eps) / max(beta_dir, eps))

        # Bisection to intersect with rho curve if possible
        def g(t):
            return beta_dir * t - beta_rho(alpha_dir * t)

        t_lo = t_left
        t_hi = t_hi_bound
        # Ensure valid alpha in (0,1)
        t_lo = max(t_lo, eps)
        t_hi = max(t_hi, t_lo + 1e-6)
        g_lo = g(t_lo)
        g_hi = g(t_hi)
        if np.isfinite(g_lo) and np.isfinite(g_hi) and g_lo * g_hi <= 0:
            # Find root for right bracket
            for _ in range(60):
                t_mid_r = 0.5 * (t_lo + t_hi)
                g_mid = g(t_mid_r)
                if not np.isfinite(g_mid):
                    break
                if abs(g_mid) < 1e-10:
                    t_hi = t_mid_r
                    break
                if g_lo * g_mid <= 0:
                    t_hi = t_mid_r
                    g_hi = g_mid
                else:
                    t_lo = t_mid_r
                    g_lo = g_mid
            t_right = t_hi
        else:
            t_right = t_hi_bound

        # Final search bracket
        t_min = t_left
        t_max = max(t_right, t_min + 1e-6)

        # print(f"Direction θ={theta:.3f} (α_dir={alpha_dir:.3f}, β_dir={beta_dir:.3f})")
        # print(f"  Bracket t in [{t_min:.6f}, {t_max:.6f}] → α in [{alpha_dir*t_min:.6f}, {alpha_dir*t_max:.6f}], β in [{beta_dir*t_min:.6f}, {beta_dir*t_max:.6f}]")

        try:
            for iter_num in range(max_bisect_iter):
                t_mid = (t_min + t_max) / 2.0
                alpha_mid = alpha_dir * t_mid
                beta_mid = beta_dir * t_mid

                # Evaluate logboyd at this point
                val = logboyd(P, alpha_mid, beta_mid,
                              its=iterations,
                              batch_size=batch_size,
                              init=init, seed=seed, g_init=g_init)

                if val > threshold:
                    # Too far inside HC region, need to increase alpha,beta (move right)
                    t_min = t_mid
                else:
                    # Too far outside HC region, need to decrease alpha,beta (move left)
                    t_max = t_mid

            # Max iterations reached, use midpoint approximation
            t_final = (t_min + t_max) / 2.0
            alpha_final = alpha_dir * t_final
            beta_final = beta_dir * t_final
            alpha_band.append(float(alpha_final))
            beta_band.append(float(beta_final))
            total_iters += max_bisect_iter

        except Exception as e:
            tqdm.write(f"Warning: Error at direction ({alpha_dir:.3f}, {beta_dir:.3f}): {e}")
            continue

    if len(alpha_band) > 0:
        avg_iters = total_iters / len(alpha_band)
        tqdm.write(f"Average binary search iterations per direction: {avg_iters:.1f}")

    return np.array(alpha_band), np.array(beta_band)


def compute_hc_boundary(P, n_directions=50, its=20, reps=10):
    """
    Compute the hypercontractivity boundary using boyd2.

    For each direction (alpha, beta), boyd2 finds the critical (r, s) values
    on the HC boundary.

    Returns:
        r_boundary: array of r values on the HC boundary
        s_boundary: array of s values on the HC boundary
    """
    r_boundary = []
    s_boundary = []

    # Sample many different directions, not just along alpha+beta=1
    # Use polar-like parametrization: theta in [0, pi/2]
    thetas = np.linspace(0.02, np.pi/2 - 0.02, n_directions)

    for theta in tqdm(thetas, desc="Computing HC boundary"):
        # Direction in "angular" space
        alpha_dir = np.cos(theta)
        beta_dir = np.sin(theta)

        try:
            # boyd2 proposes a critical (r, s) on the HC boundary
            _T, r_crit, s_crit = boyd2(P, alpha_dir, beta_dir, its=its, reps=reps, return_rs=True)
            # Validate: only accept points inside/on boundary
            val = logboyd(P, r_crit, s_crit, early_stop_on_gt_one=False)
            tol = 1e-6
            if val > tol:
                tqdm.write(f"Rejecting candidate outside HC region: theta={theta:.4f}, alpha={alpha_dir:.4f}, beta={beta_dir:.4f}, r={r_crit:.6f}, s={s_crit:.6f}, logboyd={val:.3e}")
                continue
            r_boundary.append(float(r_crit))
            s_boundary.append(float(s_crit))
        except Exception as e:
            tqdm.write(f"Warning: Error at direction ({alpha_dir:.3f}, {beta_dir:.3f}): {e}")
            continue

    return np.array(r_boundary), np.array(s_boundary)


# Certified method wrapper removed


def parse_matrix(matrix_str: str) -> torch.Tensor:
    """Parse matrix string in format 'val,val|val,val' into torch tensor."""
    rows = matrix_str.split('|')
    matrix_list = []
    for row in rows:
        values = [float(x.strip()) for x in row.split(',')]
        matrix_list.append(values)
    return torch.tensor(matrix_list, dtype=torch.float64)


def parse_vector(vector_str: str) -> torch.Tensor:
    """Parse vector string in format 'val,val,val' into torch tensor."""
    values = [float(x.strip()) for x in vector_str.split(',')]
    return torch.tensor(values, dtype=torch.float64)


def main():
    parser = argparse.ArgumentParser(description='Create contour plot of logboyd function')

    # Matrix specification
    parser.add_argument('--matrix', type=str, default=None,
                        help='Matrix in format "val,val|val,val" (overrides --size)')
    parser.add_argument('--size', type=int, nargs='+', default=[4, 4],
                        help='Matrix size as N or N M (default: 4 4, only used if --matrix not specified)')
    parser.add_argument('--seed', type=int, default=None,
                        help='Random seed for reproducibility')

    # Distribution family
    parser.add_argument('--family', type=str, default='dirichlet', choices=['dirichlet','teleport','star','er','reg'],
                        help='Distribution family: dirichlet, teleport, star, er, or reg (default: dirichlet)')
    parser.add_argument('--teleport-eps', type=float, default=0.1,
                        help='Epsilon weight for teleport family: P=(1-eps)PX⊗PY+eps R (default 0.1)')
    parser.add_argument('--teleport-trials', type=int, default=2000,
                        help='Trials to sample R and meet constraints for teleport family (default 2000)')
    parser.add_argument('--star-lazy', type=float, default=0.5,
                        help='p_stay for lazy random walk in star family (default 0.5)')
    parser.add_argument('--er-p', type=float, default=0.2,
                        help='Edge sampling probability for Erdos–Renyi graph (default 0.2)')
    parser.add_argument('--er-lazy', type=float, default=0.5,
                        help='Lazy stay probability for er family (default 0.5)')
    parser.add_argument('--er-trials', type=int, default=200,
                        help='Resampling attempts to avoid isolated vertices (default 200)')
    parser.add_argument('--reg-degree', type=int, default=3,
                        help='Degree k for random k-regular graph in reg family (default 3)')
    parser.add_argument('--reg-lazy', type=float, default=0.5,
                        help='Lazy stay probability for reg family (default 0.5)')
    parser.add_argument('--reg-trials', type=int, default=500,
                        help='Rejection sampling attempts for simple k-regular graph in reg family (default 500)')
    parser.add_argument('--walk-steps', type=int, default=1,
                        help='Use K^steps when forming P=pi*K^steps for graph families (default 1)')

    # Constraints for matrix generation
    parser.add_argument('--fixed-mi', type=float, default=None,
                        help='Target normalized mutual information I(X;Y)/H(X,Y) in [0,1]')
    parser.add_argument('--fixed-maxcorr', type=float, default=None,
                        help='Target maximal correlation')
    parser.add_argument('--fixed-spread', type=float, default=None,
                        help='Target spectral spread Σᵢ≥₃σᵢ²/σ₂²')
    parser.add_argument('--tolerance', type=float, default=0.01,
                        help='Tolerance for constraint matching (default: 0.01)')
    parser.add_argument('--max-samples', type=int, default=10000,
                        help='Maximum samples when searching for constrained matrix (default: 10000)')

    # High-gap search (quick heuristic) — find P with large spread and small rho
    parser.add_argument('--search-high-gap', action='store_true',
                        help='Search for a P with large certified→max-corr gap relative to r+s=1→certified using spread/rho heuristic')
    parser.add_argument('--search-size', type=int, default=None,
                        help='Override matrix size for high-gap search (e.g., 8 for 8x8)')
    parser.add_argument('--search-spread-min', type=float, default=2.0,
                        help='Minimum spectral spread Σᵢ≥₃σᵢ²/σ₂² for acceptance (default: 2.0)')
    parser.add_argument('--search-rho-max', type=float, default=0.25,
                        help='Maximum ρ_m for acceptance (default: 0.25)')
    parser.add_argument('--search-max-trials', type=int, default=200000,
                        help='Maximum trials for high-gap search (default: 200000)')
    parser.add_argument('--search-constructive', action='store_true',
                        help='Use constructive many-modes generator (faster than random Dirichlet for large spread)')
    parser.add_argument('--search-K', type=int, default=18,
                        help='Number of modes for constructive generator (default: 18)')
    parser.add_argument('--search-eta', type=float, default=0.17,
                        help='Strength for constructive generator (default: 0.17)')

    # Marginal constraints
    parser.add_argument('--pq', type=str, default=None,
                        help='Target row marginals as "val,val,..."')
    parser.add_argument('--pu', type=str, default=None,
                        help='Target column marginals as "val,val,..."')

    # Parameter ranges
    parser.add_argument('--alpha-min', type=float, default=0.0,
                        help='Minimum alpha value (default: 0.0)')
    parser.add_argument('--alpha-max', type=float, default=1.0,
                        help='Maximum alpha value (default: 1.0)')
    parser.add_argument('--beta-min', type=float, default=0.0,
                        help='Minimum beta value (default: 0.0)')
    parser.add_argument('--beta-max', type=float, default=1.0,
                        help='Maximum beta value (default: 1.0)')
    parser.add_argument('--grid-points', type=int, default=40,
                        help='Number of grid points per dimension (default: 40)')

    # logboyd parameters
    parser.add_argument('--iterations', type=int, default=20,
                        help='Number of iterations for logboyd (default: 20)')
    parser.add_argument('--batch-size', type=int, default=100,
                        help='Batch size for logboyd (default: 10)')
    parser.add_argument('--rand-seed', type=int, default=0,
                        help='Random seed used when init=random (default: 0)')

    # Output parameters
    parser.add_argument('--output', type=str, default=str(PLOTS_DIR / 'contour_logboyd.png'),
                        help='Output file path (default: scripts/data/plots/contour_logboyd.png)')
    parser.add_argument('--dpi', type=int, default=200,
                        help='DPI for output image (default: 200)')
    parser.add_argument('--levels', type=int, default=20,
                        help='Number of contour levels (default: 20)')
    parser.add_argument('--epsilon', type=float, default=1e-6,
                        help='Contour level offset from zero (default: 1e-6, shows -epsilon contour)')
    # Boundary options (kept minimal)
    parser.add_argument('--bisect-directions', type=int, default=50,
                        help='Number of directions for logboyd bisection (default: 50)')
    parser.add_argument('--bisect-threshold', type=float, default=-1e-4,
                        help='Threshold for logboyd at boundary (default: -1e-4)')
    parser.add_argument('--bisect-max-iters', type=int, default=30,
                        help='Max binary search iterations per direction (default: 30)')
    parser.add_argument('--bisect-init', type=str, choices=['net','random'], default='net',
                        help='Initialization for logboyd bisection band (default: net)')
    parser.add_argument('--with-boyd2', action='store_true',
                        help='Also compute and plot the boyd2 boundary (slower)')

    args = parser.parse_args()

    # Validate arguments
    num_constraints = sum([
        args.fixed_mi is not None,
        args.fixed_maxcorr is not None,
        args.fixed_spread is not None
    ])
    if num_constraints > 1:
        parser.error("Can only specify one of --fixed-mi, --fixed-maxcorr, or --fixed-spread")

    if (args.pq is None) != (args.pu is None):
        parser.error("--pq and --pu must be specified together")

    # Set random seed if provided
    if args.seed is not None:
        torch.manual_seed(args.seed)
        np.random.seed(args.seed)

    # Set default dtype
    torch.set_default_dtype(torch.float64)

    # Parse matrix or determine size
    if args.matrix is not None:
        prior_matrix = parse_matrix(args.matrix)
        size = prior_matrix.shape
        print(f"Using specified matrix: {size[0]}x{size[1]}")
    else:
        # Parse size
        if len(args.size) == 1:
            size = (args.size[0], args.size[0])
        elif len(args.size) == 2:
            size = tuple(args.size)
        else:
            raise ValueError("--size must be N or N M")
        prior_matrix = torch.ones(size, dtype=torch.float64)

    # Parse marginals if specified
    pq = parse_vector(args.pq) if args.pq else None
    pu = parse_vector(args.pu) if args.pu else None

    # Validate marginals
    if pq is not None:
        if not torch.isclose(pq.sum(), torch.tensor(1.0, dtype=torch.float64), atol=1e-6):
            parser.error(f"--pq values must sum to 1.0, got {pq.sum()}")
        if not torch.isclose(pu.sum(), torch.tensor(1.0, dtype=torch.float64), atol=1e-6):
            parser.error(f"--pu values must sum to 1.0, got {pu.sum()}")
        if len(pq) != size[0]:
            parser.error(f"--pq length ({len(pq)}) must match matrix rows ({size[0]})")
        if len(pu) != size[1]:
            parser.error(f"--pu length ({len(pu)}) must match matrix columns ({size[1]})")

    print("=" * 60)
    print("Contour Plot of logboyd Function")
    print("=" * 60)

    # Generate P matrix with constraints
    constraint_msg = []
    if args.fixed_mi is not None:
        constraint_msg.append(f"fixed normalized MI={args.fixed_mi}")
    if args.fixed_maxcorr is not None:
        constraint_msg.append(f"fixed maxcorr={args.fixed_maxcorr}")
    if args.fixed_spread is not None:
        constraint_msg.append(f"fixed spectral spread={args.fixed_spread}")
    if pq is not None:
        constraint_msg.append("with specified marginals")

    if constraint_msg:
        print(f"\nGenerating {size[0]}x{size[1]} probability matrix ({', '.join(constraint_msg)})...")
    else:
        print(f"\nGenerating random {size[0]}x{size[1]} probability matrix...")

    # Optional: search for a P likely to yield large certified→max-corr gap
    def search_high_gap_matrix():
        import numpy as np
        # Determine search size
        n = args.search_size if args.search_size is not None else size[0]
        m = n if len(size) == 1 or size[0] == size[1] else size[1]
        print(f"Searching for high-gap P on {n}x{m} with spread≥{args.search_spread_min} and ρ_m≤{args.search_rho_max}...")

        def accept(Pcand: torch.Tensor):
            sp = spectral_spread(Pcand)
            rho = float(max_correlation(Pcand))
            return sp, rho, (sp >= args.search_spread_min and rho <= args.search_rho_max)

        # Constructive many-modes generator
        if args.search_constructive:
            print("Using constructive many-modes generator...")
            rng = np.random.default_rng(args.seed if args.seed is not None else None)
            best_tuple = None
            best_score = -1e18
            for t in range(args.search_max_trials):
                A = np.zeros((n, m), dtype=np.float64)
                for _ in range(args.search_K):
                    u = rng.integers(0, 2, size=n) * 2 - 1
                    u = u - u.mean()
                    un = np.linalg.norm(u) + 1e-12
                    u = u / un
                    v = rng.integers(0, 2, size=m) * 2 - 1
                    v = v - v.mean()
                    vn = np.linalg.norm(v) + 1e-12
                    v = v / vn
                    A += np.outer(u, v)
                X = args.search_eta * A
                Pgen = torch.tensor(np.exp(X), dtype=torch.float64)
                Pgen /= Pgen.sum()
                sp, rho, ok = accept(Pgen)
                score = sp - 10.0 * rho
                if score > best_score:
                    best_score = score
                    best_tuple = (Pgen.clone(), sp, rho)
                if ok:
                    return Pgen, sp, rho, t + 1
                if (t + 1) % 200 == 0:
                    print(f"  Trial {t+1}/{args.search_max_trials}: best so far spread={best_tuple[1]:.3f}, rho={best_tuple[2]:.3f}")
            # Fallback to best seen
            print("Did not meet strict thresholds; returning best seen candidate.")
            return best_tuple[0], best_tuple[1], best_tuple[2], args.search_max_trials

        # Random Dirichlet sampling via existing helper
        print("Using Dirichlet sampling...")
        P0 = torch.ones((n, m), dtype=torch.float64)
        for t in range(args.search_max_trials):
            Pgen = generate_matrix_with_constraints(
                family='dirichlet', matrix=P0, size=(n, m),
                fixed_mi=None, fixed_maxcorr=None, pq=None, pu=None,
                tolerance=args.tolerance, max_samples=1
            )
            sp, rho, ok = accept(Pgen)
            if ok:
                return Pgen, sp, rho, t + 1
            if (t + 1) % 200 == 0:
                print(f"  Trial {t+1}/{args.search_max_trials}: spread={sp:.3f}, rho={rho:.3f}")
        # If not found, return the last candidate
        return Pgen, sp, rho, args.search_max_trials

    # If spectral spread constraint, handle it separately with sampling
    if args.search_high_gap:
        P, spread_est, rho_est, trials = search_high_gap_matrix()
        print(f"Selected P after {trials} trials: spread={spread_est:.4f}, ρ_m={rho_est:.4f}")
    elif args.fixed_spread is not None:
        print(f"Sampling matrices to match spectral spread target...")
        for attempt in range(args.max_samples):
            P_candidate = generate_matrix_with_constraints(
                family=args.family,
                matrix=prior_matrix,
                size=size,
                fixed_mi=None,
                fixed_maxcorr=None,
                pq=pq,
                pu=pu,
                tolerance=args.tolerance,
                max_samples=1
            )
            spread_candidate = spectral_spread(P_candidate)
            if abs(spread_candidate - args.fixed_spread) <= args.tolerance:
                P = P_candidate
                break
            if (attempt + 1) % 100 == 0:
                print(f"  Attempt {attempt + 1}/{args.max_samples}, current spread={spread_candidate:.4f}")
        else:
            raise ValueError(f"Could not find matrix with spectral spread {args.fixed_spread} "
                           f"after {args.max_samples} attempts")
    else:
        P = generate_matrix_with_constraints(
            family=args.family,
            matrix=prior_matrix,
            size=size,
            fixed_mi=args.fixed_mi,
            fixed_maxcorr=args.fixed_maxcorr,
            pq=pq,
            pu=pu,
            tolerance=args.tolerance,
            max_samples=args.max_samples,
            teleport_eps=args.teleport_eps,
            teleport_trials=args.teleport_trials,
            star_p_stay=args.star_lazy,
            er_p=args.er_p,
            er_lazy=args.er_lazy,
            er_trials=args.er_trials,
            reg_degree=args.reg_degree,
            reg_lazy=args.reg_lazy,
            reg_trials=args.reg_trials,
            walk_steps=args.walk_steps
        )

    print("\nGenerated matrix P:")
    print(P.numpy())
    print(f"\nRow sums: {P.sum(dim=1).numpy()}")
    print(f"Col sums: {P.sum(dim=0).numpy()}")
    print(f"Total sum: {P.sum().item():.6f}")

    # Compute matrix properties
    rho_m = float(max_correlation(P))
    MI = float(mutual_information(P))
    spread = spectral_spread(P)

    # Compute normalized MI
    P_clamped = torch.clamp(P, min=1e-12)
    H_XY = -torch.sum(P_clamped * torch.log(P_clamped))
    normalized_MI = float(MI / H_XY) if H_XY > 1e-12 else 0.0

    print(f"\nMatrix properties:")
    print(f"  Maximum correlation ρ_m = {rho_m:.4f}")
    print(f"  Mutual information I(X;Y) = {MI:.4f}")
    print(f"  Normalized MI I(X;Y)/H(X,Y) = {normalized_MI:.4f}")
    print(f"  Spectral spread Σᵢ≥₃σᵢ²/σ₂² = {spread:.4f}")
    if spread < 0.1:
        print(f"    → Low spread: rank-two-like")
    elif spread > 1.0:
        # Suppress high-spread commentary in matrix properties per request
        pass
    else:
        print(f"    → Moderate spread: intermediate behavior")

    #

    # Show constraint achievement
    if args.fixed_mi is not None:
        error = abs(normalized_MI - args.fixed_mi)
        print(f"    (target normalized MI: {args.fixed_mi:.4f}, error: {error:.6f})")
    if args.fixed_maxcorr is not None:
        error = abs(rho_m - args.fixed_maxcorr)
        print(f"    (target ρ_m: {args.fixed_maxcorr:.4f}, error: {error:.6f})")
    if args.fixed_spread is not None:
        error = abs(spread - args.fixed_spread)
        print(f"    (target spectral spread: {args.fixed_spread:.4f}, error: {error:.6f})")

    # Create parameter grid
    print(f"\nCreating {args.grid_points}x{args.grid_points} grid...")
    print(f"Alpha range: [{args.alpha_min}, {args.alpha_max}]")
    print(f"Beta range: [{args.beta_min}, {args.beta_max}]")

    # Add small epsilon to avoid singularities at exactly 0
    eps = 1e-6
    alpha_min_safe = max(args.alpha_min, eps)
    beta_min_safe = max(args.beta_min, eps)

    alpha_values = np.linspace(alpha_min_safe, args.alpha_max, args.grid_points)
    beta_values = np.linspace(beta_min_safe, args.beta_max, args.grid_points)
    alpha_grid, beta_grid = np.meshgrid(alpha_values, beta_values)

    # Evaluate logboyd over the grid using epsilon-net initialization for background
    print(f"\nEvaluating logboyd function over grid...")
    print(f"(iterations={args.iterations}, batch_size={args.batch_size}, background=net)")
    t_grid_start = time.time()

    logboyd_values = np.zeros_like(alpha_grid)
    total_points = args.grid_points ** 2

    # Add small epsilon to avoid singularities at alpha=0 or beta=0
    epsilon = 1e-6

    # Precompute net init once
    y_size = P.shape[1]
    eps_net = _epsilon_simplex_points(y_size, args.batch_size)
    g_init = torch.log(torch.clamp(eps_net, min=1e-300))
    g_init = g_init - torch.logsumexp(g_init, dim=1, keepdim=True)

    with tqdm(total=total_points, desc="Computing logboyd (net background)", unit="pt") as pbar:
        for i in range(args.grid_points):
            for j in range(args.grid_points):
                alpha = max(alpha_grid[i, j], epsilon)
                beta = max(beta_grid[i, j], epsilon)

                try:
                    value = logboyd(P, alpha, beta, its=args.iterations, batch_size=args.batch_size, init='net', g_init=g_init, early_stop_on_gt_one=False)
                    logboyd_values[i, j] = value
                except Exception as e:
                    tqdm.write(f"Warning: Error at (alpha={alpha:.3f}, beta={beta:.3f}): {e}")
                    logboyd_values[i, j] = np.nan

                pbar.update(1)

    # Compute sqrt approximation values
    sqrt_approx_values = np.sqrt(alpha_grid) + np.sqrt(beta_grid)

    if getattr(args, 'time', False):
        print(f"Grid eval took {time.time() - t_grid_start:.3f}s")
    print(f"\nlogboyd value range: [{np.nanmin(logboyd_values):.4f}, {np.nanmax(logboyd_values):.4f}]")

    # Transform values for coloring: log(-logboyd_values)
    # For logboyd_values < 0: use log(-value)
    # For logboyd_values >= 0: use -40
    log_color_values = np.full_like(logboyd_values, -40.0)
    negative_mask = logboyd_values < 0
    log_color_values[negative_mask] = np.log(-logboyd_values[negative_mask])

    print(f"log(-value) range for coloring: [{np.nanmin(log_color_values):.4f}, {np.nanmax(log_color_values):.4f}]")

    # We always compute the logboyd bisection band.

    # Compute boyd2 boundary if requested and not skipped
    r_hc = np.array([]); s_hc = np.array([])
    alpha_hc = np.array([]); beta_hc = np.array([])
    if args.with_boyd2:
        t_boyd2 = time.time()
        print(f"\nComputing hypercontractivity boundary using boyd2...")
        print(f"(Sampling directions and finding critical points)")
        r_hc, s_hc = compute_hc_boundary(P, n_directions=50, its=args.iterations, reps=10)
        # Convert to alpha,beta for plotting and reporting within this script
        alpha_hc = 1.0 / np.asarray(r_hc, dtype=float) if len(r_hc) > 0 else np.array([])
        beta_hc  = 1.0 / np.asarray(s_hc, dtype=float) if len(s_hc) > 0 else np.array([])
        print(f"\nFound {len(alpha_hc)} boundary points (boyd2)")
        if len(alpha_hc) > 0:
            print(f"alpha range: [{np.min(alpha_hc):.4f}, {np.max(alpha_hc):.4f}]")
            print(f"beta range:  [{np.min(beta_hc):.4f}, {np.max(beta_hc):.4f}]")
        if getattr(args, 'time', False):
            print(f"boyd2 boundary took {time.time() - t_boyd2:.3f}s")

    # Compute logboyd-bisect HC band (init selectable via --bisect-init; default 'net')
    alpha_bisect = np.array([]); beta_bisect = np.array([])
    alpha_bisect, beta_bisect = compute_hc_boundary_logboyd_bisect(
            P,
            n_directions=args.bisect_directions,
            threshold=args.bisect_threshold,
            logboyd_tol=1e-5,
            max_bisect_iter=args.bisect_max_iters,
            iterations=args.iterations,
            batch_size=args.batch_size,
            init=getattr(args, 'bisect_init', 'net'),
            seed=args.rand_seed,
        )

    # Create contour plot (single panel). When comparing inits, we still plot a single
    # background using the 'net' init values, and overlay both bisected bands.
    print(f"\nCreating contour plot...")

    fig, ax = plt.subplots(figsize=(10, 8))
    contour_filled = ax.contourf(alpha_grid, beta_grid, log_color_values,
                                   levels=args.levels, cmap='viridis')
    ax.contour(alpha_grid, beta_grid, logboyd_values,
                levels=args.levels, colors='black', alpha=0.3, linewidths=0.5)

    # Red fine contours removed - keeping only key theoretical curves

    # Prepare a band: sort by alpha descending and enforce endpoints (1,0)->(0,1)
    def _prepare_band(alpha: np.ndarray, beta: np.ndarray, tol: float = 1e-3):
        if alpha.size == 0:
            return alpha, beta
        a = np.asarray(alpha, dtype=float)
        b = np.asarray(beta, dtype=float)
        # Keep finite points only
        m = np.isfinite(a) & np.isfinite(b)
        a = a[m]; b = b[m]
        if a.size == 0:
            return a, b
        # Sort by alpha descending so path goes (1,0) -> (0,1)
        idx = np.argsort(-a)
        a = a[idx]; b = b[idx]
        # Optionally prune near-duplicate alpha to reduce zig-zags
        keep = [0]
        for i in range(1, len(a)):
            if abs(a[i] - a[keep[-1]]) > 1e-6 or abs(b[i] - b[keep[-1]]) > 1e-6:
                keep.append(i)
        a = a[keep]; b = b[keep]
        # Enforce endpoints
        if not (abs(a[0] - 1.0) <= tol and abs(b[0] - 0.0) <= tol):
            a = np.concatenate([[1.0], a]); b = np.concatenate([[0.0], b])
        if not (abs(a[-1] - 0.0) <= tol and abs(b[-1] - 1.0) <= tol):
            a = np.concatenate([a, [0.0]]); b = np.concatenate([b, [1.0]])
        return a, b

    # Plot the HC boundary computed using boyd2 (alpha,beta already computed)
    if args.with_boyd2 and len(alpha_hc) > 0:
        ahc, bhc = _prepare_band(np.asarray(alpha_hc), np.asarray(beta_hc))
        ax.plot(ahc, bhc, 'o-', color='magenta', markersize=4,
                linewidth=3, alpha=1.0, label='HC boundary (boyd2)', zorder=20)

    # Overlay logboyd-bisect HC band
    if len(alpha_bisect) > 0:
        ar, br = _prepare_band(alpha_bisect, beta_bisect)
        ax.plot(ar, br,
                color='cyan', linestyle='--', linewidth=3.0, alpha=0.95,
                marker='x', markersize=5, label=f'HC (bisect, {getattr(args, "bisect_init", "net")})', zorder=26)

    # Certified boundary removed

    # Maximal-correlation envelope curves removed - keeping only key theoretical curves

    # Add maximal correlation squared curve: ρ_m² = (1/α - 1)(1/β - 1)
    # Rearranging: β = (1 - α)/(1 - α + αρ_m²) for α ∈ [0,1]
    # Extend as close to α=1 and β=1 as possible
    alpha_start = max(args.alpha_min, 0.001)
    alpha_end = min(args.alpha_max, 0.9999)
    alpha_rho_curve = np.linspace(alpha_start, alpha_end, 1000)
    beta_rho_curve = np.zeros_like(alpha_rho_curve)

    for i, a in enumerate(alpha_rho_curve):
        denominator = (1.0 - a) + a * rho_m**2
        if abs(denominator) > 1e-9:
            beta_rho_curve[i] = (1.0 - a) / denominator
        else:
            beta_rho_curve[i] = np.nan

    # Filter valid points
    mask_rho_curve = (beta_rho_curve >= args.beta_min) & (beta_rho_curve <= args.beta_max) & ~np.isnan(beta_rho_curve)

    if np.any(mask_rho_curve):
        ax.plot(alpha_rho_curve[mask_rho_curve], beta_rho_curve[mask_rho_curve],
                color='brown', linewidth=3, linestyle='-', alpha=0.95, zorder=16)

    # SDPI bounds removed

    # Hölder-Rényi curves removed - not better than red (α+β=1) and brown (ρ_m²) curves

    # Empirical bound removed - keeping only theoretical curves

    # Add the curve alpha + beta = 1
    # Solving for beta: beta = 1 - alpha
    alpha_curve = np.linspace(args.alpha_min, args.alpha_max, 500)
    beta_curve = 1 - alpha_curve

    # Filter to only show beta values within the plot range
    mask = (beta_curve >= args.beta_min) & (beta_curve <= args.beta_max)
    alpha_curve_filtered = alpha_curve[mask]
    beta_curve_filtered = beta_curve[mask]

    # Create legend handles
    from matplotlib.lines import Line2D
    legend_elements = []

    if len(alpha_curve_filtered) > 0:
        ax.plot(alpha_curve_filtered, beta_curve_filtered,
                'r--', linewidth=2)
        legend_elements.append(Line2D([0], [0], color='r', linestyle='-', linewidth=2,
                                     label=r'$\alpha + \beta = 1$ (lower bound)'))

    if args.with_boyd2 and len(alpha_hc) > 0:
        legend_elements.append(Line2D([0], [0], color='magenta', # marker='o', markersize=4,
                                     linewidth=3, label=r'HC boundary (boyd2)'))

    # No legend entry for certified boundary

    if len(alpha_bisect) > 0:
        legend_elements.append(Line2D([0], [0], color='cyan', # marker='x', markersize=4,
                                     linewidth=2.5, label=f'HC (bisect, {getattr(args, "bisect_init", "net")})'))

    # Add brown curve to legend if it was plotted
    if np.any(mask_rho_curve):
        legend_elements.append(Line2D([0], [0], color='brown', linewidth=3, linestyle='-', alpha=0.95,
                                     label=r'$\rho_m^2 = (1/\alpha-1)(1/\beta-1)$'))
    # No SDPI legend entries

    ax.legend(handles=legend_elements, loc='best', fontsize=8)

    # ---- Areas between curves: (r+s=1) ↔ true ↔ max-corr ----
    # Choose a "true" band: prefer logboyd-bisect, else boyd2 if requested
    true_a = None; true_b = None
    if len(alpha_bisect) > 1:
        true_a, true_b = _prepare_band(alpha_bisect, beta_bisect)
    elif args.with_boyd2 and 'ahc' in locals() and len(ahc) > 1:
        true_a, true_b = ahc.copy(), bhc.copy()

    def trapezoid_area(x, y_top, y_bot):
        if len(x) < 2:
            return 0.0
        dy = np.maximum(0.0, y_top - y_bot)
        return float(np.trapz(dy, x))

    area_red_to_true = None
    area_true_to_rho = None
    if true_a is not None and len(true_a) > 1:
        # Sort by alpha ascending
        order = np.argsort(true_a)
        t_alpha = np.asarray(true_a)[order]
        t_beta = np.asarray(true_b)[order]

        # Clip to plotting box
        mask = (t_alpha >= args.alpha_min) & (t_alpha <= args.alpha_max)
        t_alpha = t_alpha[mask]
        t_beta = t_beta[mask]

        if len(t_alpha) > 1:
            # Area between red line (beta=1-alpha) and true
            beta_red_on_true = 1.0 - t_alpha
            area_red_to_true = trapezoid_area(t_alpha, t_beta, beta_red_on_true)

            # Area between true and max-corr (brown)
            # Interpolate brown curve to t_alpha support
            # Build alpha_rho_curve and beta_rho_curve already computed above
            # Ensure within bounds
            ar_mask = (alpha_rho_curve >= t_alpha.min()) & (alpha_rho_curve <= t_alpha.max()) & np.isfinite(beta_rho_curve)
            if np.any(ar_mask):
                beta_rho_interp = np.interp(t_alpha, alpha_rho_curve[ar_mask], beta_rho_curve[ar_mask])
                area_true_to_rho = trapezoid_area(t_alpha, beta_rho_interp, t_beta)


    if area_red_to_true is not None:
        print(f"\nArea (r+s=1 → true): {area_red_to_true:.6f}")
    else:
        print("\nArea (r+s=1 → true): not available")
    if area_true_to_rho is not None:
        print(f"Area (true → max-corr): {area_true_to_rho:.6f}")
    else:
        print("Area (true → max-corr): not available")
    # SDPI wedge areas removed

    # Certified-based area metrics removed
    gap_ratio = None

    # Add colorbar
    cbar = plt.colorbar(contour_filled, ax=ax)
    cbar.set_label(r'$\inf_T D(T \| P) - \alpha D(T_X \| P_X) - \beta D(T_Y \| P_Y)$',
                   rotation=270, labelpad=25)

    # Labels and title
    ax.set_xlabel('alpha', fontsize=12)
    ax.set_ylabel('beta', fontsize=12)
    ax.set_title(f'Contour Plot of logboyd Function\n(Matrix size: {size[0]}x{size[1]})', fontsize=14)

    # Add grid
    ax.grid(True, alpha=0.2)

    plt.tight_layout()

    # Ensure output directory exists
    output_dir = os.path.dirname(args.output)
    if output_dir and not os.path.exists(output_dir):
        os.makedirs(output_dir)

    # Save figure
    print(f"\nSaving figure to {args.output}...")
    plt.savefig(args.output, dpi=args.dpi, bbox_inches='tight')
    print("Done!")

    # Save data as well
    data_output = args.output.replace('.png', '_data.npz')
    np.savez(data_output,
             alpha_grid=alpha_grid,
             beta_grid=beta_grid,
             logboyd_values=logboyd_values,
             alpha_hc_boundary=alpha_hc,
             beta_hc_boundary=beta_hc,
             sqrt_approx_values=sqrt_approx_values,
             P=P.numpy(),
             alpha_rho_curve=alpha_rho_curve,
             beta_rho_curve=beta_rho_curve,
             mask_rho_curve=mask_rho_curve,
             gap_area_ratio=gap_ratio,
             area_red_to_true=area_red_to_true if 'area_red_to_true' in locals() else None,
             area_true_to_rho=area_true_to_rho if 'area_true_to_rho' in locals() else None)
    print(f"Data saved to {data_output}")


if __name__ == "__main__":
    main()
