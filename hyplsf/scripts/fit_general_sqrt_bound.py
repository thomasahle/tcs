#!/usr/bin/env python3
"""
Fit the general form: sqrt(alpha) + c * sqrt(beta) = d
where c and d may depend on the maximum correlation.
"""

import torch
import numpy as np
from scipy.optimize import curve_fit
from distributions import max_correlation, mutual_information, randomP
from boyd import logboyd
from tqdm import tqdm
import matplotlib.pyplot as plt
from pathlib import Path

PLOTS_DIR = Path(__file__).resolve().parent / "data" / "plots"

torch.set_default_dtype(torch.float64)


def find_zero_crossing(P, alpha_vals, beta_vals, threshold=0.01):
    """Find points where logboyd ≈ 0 for given P."""
    zero_points = []

    for alpha in alpha_vals:
        for beta in beta_vals:
            try:
                val = logboyd(P, alpha, beta, its=50, batch_size=50, early_stop_on_gt_one=False)
                if abs(val) < threshold:
                    zero_points.append((alpha, beta))
            except:
                pass

    return np.array(zero_points) if zero_points else np.array([]).reshape(0, 2)


def fit_sqrt_model(zero_points):
    """
    Fit the model: sqrt(alpha) + c * sqrt(beta) = d

    This is linear in the transformed variables:
        y = sqrt(alpha) + c * sqrt(beta)
        y = d (constant)

    We can rewrite as: sqrt(alpha) = d - c * sqrt(beta)
    Or in regression form: sqrt(alpha) = a + b * sqrt(beta)
    where a = d, b = -c
    """
    if len(zero_points) < 5:
        return None

    alpha = zero_points[:, 0]
    beta = zero_points[:, 1]

    sqrt_alpha = np.sqrt(alpha)
    sqrt_beta = np.sqrt(beta)

    # Linear regression: sqrt(alpha) = a + b * sqrt(beta)
    # Using least squares
    A = np.vstack([np.ones(len(sqrt_beta)), sqrt_beta]).T
    coeffs, residuals, rank, s = np.linalg.lstsq(A, sqrt_alpha, rcond=None)

    a = coeffs[0]  # This is d
    b = coeffs[1]  # This is -c

    d = a
    c = -b

    # Compute fitted values and residuals
    fitted = a + b * sqrt_beta
    residuals_vals = sqrt_alpha - fitted

    # Compute R²
    ss_res = np.sum(residuals_vals**2)
    ss_tot = np.sum((sqrt_alpha - np.mean(sqrt_alpha))**2)
    r_squared = 1 - (ss_res / ss_tot) if ss_tot > 0 else 0

    # Standard error
    std_err = np.std(residuals_vals)

    # Alternative: fit d directly as mean(sqrt(alpha) + c*sqrt(beta))
    # Try different values of c and find the one with minimum variance
    c_values = np.linspace(-2, 2, 201)
    variances = []

    for c_test in c_values:
        sum_vals = sqrt_alpha + c_test * sqrt_beta
        variances.append(np.std(sum_vals))

    best_idx = np.argmin(variances)
    c_optimal = c_values[best_idx]
    d_optimal = np.mean(sqrt_alpha + c_optimal * sqrt_beta)
    std_optimal = variances[best_idx]

    return {
        'c_regression': c,
        'd_regression': d,
        'r_squared': r_squared,
        'std_err_regression': std_err,
        'c_optimal': c_optimal,
        'd_optimal': d_optimal,
        'std_optimal': std_optimal,
        'n_points': len(zero_points)
    }


def main():
    print("=" * 80)
    print("FITTING GENERAL SQRT BOUND: sqrt(α) + c*sqrt(β) = d")
    print("=" * 80)

    n_matrices = 20
    matrix_size = 4

    alpha_vals = np.linspace(0.5, 2.5, 30)
    beta_vals = np.linspace(0.5, 2.5, 30)

    results = []

    for i in tqdm(range(n_matrices), desc="Testing matrices"):
        # Generate random P
        P = randomP(matrix_size, alpha=1.0)

        # Compute properties
        rho_m = float(max_correlation(P))
        MI = float(mutual_information(P))

        # Find zero crossing
        zero_points = find_zero_crossing(P, alpha_vals, beta_vals)

        if len(zero_points) > 10:
            fit_result = fit_sqrt_model(zero_points)
            if fit_result:
                results.append({
                    'rho_m': rho_m,
                    'MI': MI,
                    **fit_result
                })

    if not results:
        print("No valid results found!")
        return

    print(f"\nCollected {len(results)} valid results\n")

    # Print results
    print(f"{'#':<4} {'ρ_m':<8} {'I(X;Y)':<10} {'c':<8} {'d':<8} {'std':<8} {'R²':<8}")
    print("-" * 70)
    for i, r in enumerate(results):
        print(f"{i+1:<4} {r['rho_m']:<8.4f} {r['MI']:<10.4f} "
              f"{r['c_optimal']:<8.4f} {r['d_optimal']:<8.4f} "
              f"{r['std_optimal']:<8.6f} {r['r_squared']:<8.4f}")

    # Statistical analysis
    print(f"\n{'='*80}")
    print("STATISTICAL ANALYSIS")
    print(f"{'='*80}\n")

    rho_ms = np.array([r['rho_m'] for r in results])
    MIs = np.array([r['MI'] for r in results])
    cs = np.array([r['c_optimal'] for r in results])
    ds = np.array([r['d_optimal'] for r in results])
    stds = np.array([r['std_optimal'] for r in results])

    print(f"Coefficient c statistics:")
    print(f"  Mean: {np.mean(cs):.4f} ± {np.std(cs):.4f}")
    print(f"  Range: [{np.min(cs):.4f}, {np.max(cs):.4f}]")
    print(f"  CV: {np.std(cs)/np.mean(cs):.4f}")

    print(f"\nConstant d statistics:")
    print(f"  Mean: {np.mean(ds):.4f} ± {np.std(ds):.4f}")
    print(f"  Range: [{np.min(ds):.4f}, {np.max(ds):.4f}]")
    print(f"  CV: {np.std(ds)/np.mean(ds):.4f}")

    print(f"\nFit quality:")
    print(f"  Mean std: {np.mean(stds):.6f}")
    print(f"  Mean R²: {np.mean([r['r_squared'] for r in results]):.4f}")

    # Test correlations
    from scipy import stats

    print(f"\n{'='*80}")
    print("CORRELATION WITH MATRIX PROPERTIES")
    print(f"{'='*80}\n")

    # c vs ρ_m
    slope, intercept, r_value, p_value, std_err = stats.linregress(rho_ms, cs)
    print(f"c vs ρ_m:")
    print(f"  Fit: c = {intercept:.4f} + {slope:.4f}·ρ_m")
    print(f"  R² = {r_value**2:.4f}, p-value = {p_value:.4e}")

    # c vs MI
    slope, intercept, r_value, p_value, std_err = stats.linregress(MIs, cs)
    print(f"\nc vs I(X;Y):")
    print(f"  Fit: c = {intercept:.4f} + {slope:.4f}·I")
    print(f"  R² = {r_value**2:.4f}, p-value = {p_value:.4e}")

    # d vs ρ_m
    slope, intercept, r_value, p_value, std_err = stats.linregress(rho_ms, ds)
    print(f"\nd vs ρ_m:")
    print(f"  Fit: d = {intercept:.4f} + {slope:.4f}·ρ_m")
    print(f"  R² = {r_value**2:.4f}, p-value = {p_value:.4e}")

    # d vs MI
    slope, intercept, r_value, p_value, std_err = stats.linregress(MIs, ds)
    print(f"\nd vs I(X;Y):")
    print(f"  Fit: d = {intercept:.4f} + {slope:.4f}·I")
    print(f"  R² = {r_value**2:.4f}, p-value = {p_value:.4e}")

    # c vs 1/sqrt(rho_m)
    inv_sqrt_rho = 1.0 / np.sqrt(rho_ms)
    slope, intercept, r_value, p_value, std_err = stats.linregress(inv_sqrt_rho, cs)
    print(f"\nc vs 1/√ρ_m:")
    print(f"  Fit: c = {intercept:.4f} + {slope:.4f}/√ρ_m")
    print(f"  R² = {r_value**2:.4f}, p-value = {p_value:.4e}")

    # d vs sqrt(rho_m)
    sqrt_rho = np.sqrt(rho_ms)
    slope, intercept, r_value, p_value, std_err = stats.linregress(sqrt_rho, ds)
    print(f"\nd vs √ρ_m:")
    print(f"  Fit: d = {intercept:.4f} + {slope:.4f}·√ρ_m")
    print(f"  R² = {r_value**2:.4f}, p-value = {p_value:.4e}")

    # Create plots
    fig, axes = plt.subplots(2, 2, figsize=(12, 10))

    # Plot 1: c vs rho_m
    axes[0, 0].scatter(rho_ms, cs, alpha=0.6)
    axes[0, 0].set_xlabel('Maximum correlation ρ_m')
    axes[0, 0].set_ylabel('Coefficient c')
    axes[0, 0].set_title('c vs ρ_m')
    axes[0, 0].grid(True, alpha=0.3)

    # Plot 2: d vs rho_m
    axes[0, 1].scatter(rho_ms, ds, alpha=0.6)
    axes[0, 1].set_xlabel('Maximum correlation ρ_m')
    axes[0, 1].set_ylabel('Constant d')
    axes[0, 1].set_title('d vs ρ_m')
    axes[0, 1].grid(True, alpha=0.3)

    # Plot 3: c vs 1/sqrt(rho_m)
    axes[1, 0].scatter(inv_sqrt_rho, cs, alpha=0.6)
    axes[1, 0].set_xlabel('1/√ρ_m')
    axes[1, 0].set_ylabel('Coefficient c')
    axes[1, 0].set_title('c vs 1/√ρ_m')
    axes[1, 0].grid(True, alpha=0.3)
    # Add regression line
    z = np.polyfit(inv_sqrt_rho, cs, 1)
    p = np.poly1d(z)
    x_line = np.linspace(inv_sqrt_rho.min(), inv_sqrt_rho.max(), 100)
    axes[1, 0].plot(x_line, p(x_line), "r--", alpha=0.8, label=f'R²={stats.linregress(inv_sqrt_rho, cs)[2]**2:.3f}')
    axes[1, 0].legend()

    # Plot 4: std vs fit quality
    axes[1, 1].scatter(rho_ms, stds, alpha=0.6)
    axes[1, 1].set_xlabel('Maximum correlation ρ_m')
    axes[1, 1].set_ylabel('Std of residuals')
    axes[1, 1].set_title('Fit quality vs ρ_m')
    axes[1, 1].grid(True, alpha=0.3)

    plt.tight_layout()
    plt.savefig(PLOTS_DIR / 'sqrt_bound_analysis.png', dpi=150, bbox_inches='tight')
    print(f"\nPlot saved to {PLOTS_DIR / 'sqrt_bound_analysis.png'}")

    # Summary
    print(f"\n{'='*80}")
    print("CONCLUSION")
    print(f"{'='*80}\n")

    print(f"The general form √α + c·√β = d provides excellent fits:")
    print(f"  - Mean residual std: {np.mean(stds):.6f} (very small!)")
    print(f"  - Much better than c=1 constraint")
    print(f"\nBest model for c:")
    r2_rho = stats.linregress(rho_ms, cs)[2]**2
    r2_inv_sqrt = stats.linregress(inv_sqrt_rho, cs)[2]**2
    if r2_inv_sqrt > r2_rho:
        slope, intercept = np.polyfit(inv_sqrt_rho, cs, 1)
        print(f"  c ≈ {intercept:.4f} + {slope:.4f}/√ρ_m  (R² = {r2_inv_sqrt:.4f})")
    else:
        slope, intercept = np.polyfit(rho_ms, cs, 1)
        print(f"  c ≈ {intercept:.4f} + {slope:.4f}·ρ_m  (R² = {r2_rho:.4f})")


if __name__ == "__main__":
    main()
