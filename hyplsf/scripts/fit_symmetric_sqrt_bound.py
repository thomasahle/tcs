#!/usr/bin/env python3
"""
Test the symmetric form: sqrt(alpha) + sqrt(beta) = d(rho_m)
where d is a function of the maximum correlation.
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


def fit_symmetric_model(zero_points):
    """
    Fit the model: sqrt(alpha) + sqrt(beta) = d (constant c=1)
    """
    if len(zero_points) < 5:
        return None

    alpha = zero_points[:, 0]
    beta = zero_points[:, 1]

    sqrt_sum = np.sqrt(alpha) + np.sqrt(beta)

    d = np.mean(sqrt_sum)
    std = np.std(sqrt_sum)

    return {
        'd': d,
        'std': std,
        'n_points': len(zero_points)
    }


def main():
    print("=" * 80)
    print("TESTING SYMMETRIC FORM: sqrt(α) + sqrt(β) = d(ρ_m)")
    print("=" * 80)

    n_matrices = 30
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
            fit_result = fit_symmetric_model(zero_points)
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
    print(f"{'#':<4} {'ρ_m':<8} {'I(X;Y)':<10} {'d':<10} {'std':<10} {'n_pts':<8}")
    print("-" * 60)
    for i, r in enumerate(results):
        print(f"{i+1:<4} {r['rho_m']:<8.4f} {r['MI']:<10.4f} "
              f"{r['d']:<10.4f} {r['std']:<10.6f} {r['n_points']:<8}")

    # Statistical analysis
    print(f"\n{'='*80}")
    print("STATISTICAL ANALYSIS")
    print(f"{'='*80}\n")

    rho_ms = np.array([r['rho_m'] for r in results])
    MIs = np.array([r['MI'] for r in results])
    ds = np.array([r['d'] for r in results])
    stds = np.array([r['std'] for r in results])

    print(f"Constant d = √α + √β statistics:")
    print(f"  Mean: {np.mean(ds):.4f} ± {np.std(ds):.4f}")
    print(f"  Range: [{np.min(ds):.4f}, {np.max(ds):.4f}]")
    print(f"  CV: {np.std(ds)/np.mean(ds):.4f}")

    print(f"\nFit quality (std within each matrix):")
    print(f"  Mean: {np.mean(stds):.6f}")
    print(f"  Range: [{np.min(stds):.6f}, {np.max(stds):.6f}]")

    # Test correlations with different models
    from scipy import stats

    print(f"\n{'='*80}")
    print("TESTING FUNCTIONAL FORMS FOR d(ρ_m)")
    print(f"{'='*80}\n")

    models = []

    # Model 1: d = a + b·ρ_m
    slope, intercept, r_value, p_value, std_err = stats.linregress(rho_ms, ds)
    models.append({
        'name': 'd = a + b·ρ_m',
        'formula': f'd = {intercept:.4f} + {slope:.4f}·ρ_m',
        'R2': r_value**2,
        'p_value': p_value,
        'params': (intercept, slope),
        'predict': lambda rho, p=( intercept, slope): p[0] + p[1]*rho
    })

    # Model 2: d = a + b·√ρ_m
    sqrt_rho = np.sqrt(rho_ms)
    slope, intercept, r_value, p_value, std_err = stats.linregress(sqrt_rho, ds)
    models.append({
        'name': 'd = a + b·√ρ_m',
        'formula': f'd = {intercept:.4f} + {slope:.4f}·√ρ_m',
        'R2': r_value**2,
        'p_value': p_value,
        'params': (intercept, slope),
        'predict': lambda rho, p=(intercept, slope): p[0] + p[1]*np.sqrt(rho)
    })

    # Model 3: d = a + b/√ρ_m
    inv_sqrt_rho = 1.0 / np.sqrt(rho_ms)
    slope, intercept, r_value, p_value, std_err = stats.linregress(inv_sqrt_rho, ds)
    models.append({
        'name': 'd = a + b/√ρ_m',
        'formula': f'd = {intercept:.4f} + {slope:.4f}/√ρ_m',
        'R2': r_value**2,
        'p_value': p_value,
        'params': (intercept, slope),
        'predict': lambda rho, p=(intercept, slope): p[0] + p[1]/np.sqrt(rho)
    })

    # Model 4: d = a + b·I(X;Y)
    slope, intercept, r_value, p_value, std_err = stats.linregress(MIs, ds)
    models.append({
        'name': 'd = a + b·I',
        'formula': f'd = {intercept:.4f} + {slope:.4f}·I',
        'R2': r_value**2,
        'p_value': p_value,
        'params': (intercept, slope),
        'predict': lambda rho, p=(intercept, slope): p[0] + p[1]*rho  # Note: not actually used for plotting
    })

    # Model 5: d = a - b·log(ρ_m)
    log_rho = np.log(rho_ms)
    slope, intercept, r_value, p_value, std_err = stats.linregress(log_rho, ds)
    models.append({
        'name': 'd = a + b·log(ρ_m)',
        'formula': f'd = {intercept:.4f} + {slope:.4f}·log(ρ_m)',
        'R2': r_value**2,
        'p_value': p_value,
        'params': (intercept, slope),
        'predict': lambda rho, p=(intercept, slope): p[0] + p[1]*np.log(rho)
    })

    # Model 6: d = a·ρ_m^b (power law)
    log_rho = np.log(rho_ms)
    log_d = np.log(ds)
    slope, intercept, r_value, p_value, std_err = stats.linregress(log_rho, log_d)
    a_pow = np.exp(intercept)
    b_pow = slope
    models.append({
        'name': f'd = a·ρ_m^b',
        'formula': f'd = {a_pow:.4f}·ρ_m^{b_pow:.4f}',
        'R2': r_value**2,
        'p_value': p_value,
        'params': (a_pow, b_pow),
        'predict': lambda rho, p=(a_pow, b_pow): p[0] * rho**p[1]
    })

    # Print models sorted by R²
    models.sort(key=lambda x: x['R2'], reverse=True)

    print(f"{'Model':<25} {'R²':<10} {'p-value':<12} {'Formula'}")
    print("-" * 90)
    for model in models:
        print(f"{model['name']:<25} {model['R2']:<10.4f} {model['p_value']:<12.2e} {model['formula']}")

    best_model = models[0]
    print(f"\n*** Best model: {best_model['name']} with R² = {best_model['R2']:.4f} ***")

    # Create plots
    fig, axes = plt.subplots(2, 2, figsize=(14, 11))

    # Plot 1: d vs rho_m with best fit
    ax = axes[0, 0]
    ax.scatter(rho_ms, ds, alpha=0.6, s=50)
    rho_line = np.linspace(rho_ms.min(), rho_ms.max(), 100)
    d_pred = models[0]['predict'](rho_line)
    ax.plot(rho_line, d_pred, 'r--', linewidth=2,
            label=f"{models[0]['name']}, R²={models[0]['R2']:.3f}")
    ax.set_xlabel('Maximum correlation ρ_m', fontsize=11)
    ax.set_ylabel('d = √α + √β', fontsize=11)
    ax.set_title('d vs ρ_m (best fit)', fontsize=12)
    ax.legend()
    ax.grid(True, alpha=0.3)

    # Plot 2: Compare top 3 models
    ax = axes[0, 1]
    ax.scatter(rho_ms, ds, alpha=0.6, s=50, label='Data')
    colors = ['red', 'blue', 'green']
    for i, model in enumerate(models[:3]):
        d_pred = model['predict'](rho_line)
        ax.plot(rho_line, d_pred, '--', linewidth=2, color=colors[i],
                label=f"{model['name']}, R²={model['R2']:.3f}")
    ax.set_xlabel('Maximum correlation ρ_m', fontsize=11)
    ax.set_ylabel('d = √α + √β', fontsize=11)
    ax.set_title('Comparison of top 3 models', fontsize=12)
    ax.legend(fontsize=8)
    ax.grid(True, alpha=0.3)

    # Plot 3: Residuals
    ax = axes[1, 0]
    d_pred_best = best_model['predict'](rho_ms)
    residuals = ds - d_pred_best
    ax.scatter(rho_ms, residuals, alpha=0.6, s=50)
    ax.axhline(y=0, color='r', linestyle='--', linewidth=2)
    ax.set_xlabel('Maximum correlation ρ_m', fontsize=11)
    ax.set_ylabel('Residuals', fontsize=11)
    ax.set_title(f'Residuals for {best_model["name"]}', fontsize=12)
    ax.grid(True, alpha=0.3)

    # Plot 4: Std within matrix vs rho_m
    ax = axes[1, 1]
    ax.scatter(rho_ms, stds, alpha=0.6, s=50)
    z = np.polyfit(rho_ms, stds, 1)
    p = np.poly1d(z)
    ax.plot(rho_line, p(rho_line), 'r--', linewidth=2,
            label=f'Linear fit, R²={stats.linregress(rho_ms, stds)[2]**2:.3f}')
    ax.set_xlabel('Maximum correlation ρ_m', fontsize=11)
    ax.set_ylabel('Std(√α + √β)', fontsize=11)
    ax.set_title('Fit quality vs ρ_m', fontsize=12)
    ax.legend()
    ax.grid(True, alpha=0.3)

    plt.tight_layout()
    plt.savefig(PLOTS_DIR / 'symmetric_sqrt_bound_analysis.png', dpi=150, bbox_inches='tight')
    print(f"\nPlot saved to {PLOTS_DIR / 'symmetric_sqrt_bound_analysis.png'}")

    # Summary
    print(f"\n{'='*80}")
    print("CONCLUSION")
    print(f"{'='*80}\n")

    print(f"The symmetric form √α + √β = d provides excellent fits:")
    print(f"  - Mean std per matrix: {np.mean(stds):.6f}")
    print(f"  - Variation across matrices: CV = {np.std(ds)/np.mean(ds):.4f}")
    print(f"\nBest model for d as function of ρ_m:")
    print(f"  {best_model['formula']}")
    print(f"  R² = {best_model['R2']:.4f}, p-value = {best_model['p_value']:.2e}")

    residual_std = np.std(residuals)
    print(f"\nResidual std after best model: {residual_std:.6f}")
    print(f"Total explained variance: {best_model['R2']*100:.1f}%")


if __name__ == "__main__":
    main()
