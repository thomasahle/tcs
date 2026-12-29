#!/usr/bin/env python3
"""
Analyze the relationship between the sqrt constant and matrix properties.
"""

import torch
import numpy as np
from distributions import max_correlation, mutual_information, randomP
from boyd import logboyd
from tqdm import tqdm

torch.set_default_dtype(torch.float64)


def find_sqrt_constant(P, alpha_vals, beta_vals):
    """Find the best sqrt constant for the zero crossing."""
    zero_points = []

    for alpha in alpha_vals:
        for beta in beta_vals:
            try:
                val = logboyd(P, alpha, beta, its=50, batch_size=50, early_stop_on_gt_one=False)
                if abs(val) < 0.01:  # Near zero
                    zero_points.append((alpha, beta))
            except:
                pass

    if len(zero_points) < 5:
        return None

    zero_points = np.array(zero_points)
    alpha = zero_points[:, 0]
    beta = zero_points[:, 1]

    sqrt_sum = np.sqrt(alpha) + np.sqrt(beta)

    return {
        'mean': np.mean(sqrt_sum),
        'std': np.std(sqrt_sum),
        'min': np.min(sqrt_sum),
        'max': np.max(sqrt_sum)
    }


def main():
    print("=" * 80)
    print("ANALYZING RELATIONSHIP BETWEEN SQRT CONSTANT AND MATRIX PROPERTIES")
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

        # Find sqrt constant
        sqrt_data = find_sqrt_constant(P, alpha_vals, beta_vals)

        if sqrt_data:
            results.append({
                'rho_m': rho_m,
                'MI': MI,
                'sqrt_mean': sqrt_data['mean'],
                'sqrt_std': sqrt_data['std'],
                'sqrt_min': sqrt_data['min'],
                'sqrt_max': sqrt_data['max'],
            })

    if not results:
        print("No valid results found!")
        return

    print(f"\nCollected {len(results)} valid results\n")

    # Print results
    print(f"{'Matrix':<8} {'ρ_m':<8} {'I(X;Y)':<10} {'√α+√β':<10} {'std':<8}")
    print("-" * 60)
    for i, r in enumerate(results):
        print(f"{i+1:<8} {r['rho_m']:<8.4f} {r['MI']:<10.4f} {r['sqrt_mean']:<10.4f} {r['sqrt_std']:<8.4f}")

    # Test various hypotheses
    print(f"\n{'='*80}")
    print("TESTING HYPOTHESES")
    print(f"{'='*80}\n")

    sqrt_means = np.array([r['sqrt_mean'] for r in results])
    rho_ms = np.array([r['rho_m'] for r in results])
    MIs = np.array([r['MI'] for r in results])

    # Overall statistics
    print(f"Overall statistics:")
    print(f"  √α+√β: {np.mean(sqrt_means):.4f} ± {np.std(sqrt_means):.4f}")
    print(f"  Range: [{np.min(sqrt_means):.4f}, {np.max(sqrt_means):.4f}]")
    print(f"  Coefficient of variation: {np.std(sqrt_means)/np.mean(sqrt_means):.4f}")

    # Test hypothesis: constant (no dependence)
    print(f"\nHypothesis 1: √α+√β = c (constant)")
    print(f"  Coefficient of variation: {np.std(sqrt_means)/np.mean(sqrt_means):.4f}")
    print(f"  Verdict: {'GOOD' if np.std(sqrt_means)/np.mean(sqrt_means) < 0.05 else 'NEEDS REFINEMENT'}")

    # Test hypothesis: linear in MI
    print(f"\nHypothesis 2: √α+√β = a + b·I(X;Y)")
    from scipy import stats
    slope, intercept, r_value, p_value, std_err = stats.linregress(MIs, sqrt_means)
    print(f"  Fit: √α+√β = {intercept:.4f} + {slope:.4f}·I")
    print(f"  R² = {r_value**2:.4f}")
    predicted = intercept + slope * MIs
    residuals = sqrt_means - predicted
    print(f"  Residual std: {np.std(residuals):.4f}")
    print(f"  Verdict: {'GOOD' if r_value**2 > 0.7 else 'WEAK CORRELATION'}")

    # Test hypothesis: linear in ρ_m
    print(f"\nHypothesis 3: √α+√β = a + b·ρ_m")
    slope, intercept, r_value, p_value, std_err = stats.linregress(rho_ms, sqrt_means)
    print(f"  Fit: √α+√β = {intercept:.4f} + {slope:.4f}·ρ_m")
    print(f"  R² = {r_value**2:.4f}")
    predicted = intercept + slope * rho_ms
    residuals = sqrt_means - predicted
    print(f"  Residual std: {np.std(residuals):.4f}")
    print(f"  Verdict: {'GOOD' if r_value**2 > 0.7 else 'WEAK CORRELATION'}")

    # Test hypothesis: √(2 + c·MI)
    print(f"\nHypothesis 4: √α+√β = √(a + b·I)")
    # (√α+√β)² = a + b·I
    sqrt_squared = sqrt_means ** 2
    slope, intercept, r_value, p_value, std_err = stats.linregress(MIs, sqrt_squared)
    print(f"  Fit: (√α+√β)² = {intercept:.4f} + {slope:.4f}·I")
    print(f"  Or: √α+√β = √({intercept:.4f} + {slope:.4f}·I)")
    print(f"  R² = {r_value**2:.4f}")
    predicted_sqrt = np.sqrt(intercept + slope * MIs)
    residuals = sqrt_means - predicted_sqrt
    print(f"  Residual std: {np.std(residuals):.4f}")
    print(f"  Verdict: {'GOOD' if r_value**2 > 0.7 else 'WEAK CORRELATION'}")

    # Test hypothesis: 1 + c·√MI
    print(f"\nHypothesis 5: √α+√β = a + b·√I")
    sqrt_MI = np.sqrt(MIs)
    slope, intercept, r_value, p_value, std_err = stats.linregress(sqrt_MI, sqrt_means)
    print(f"  Fit: √α+√β = {intercept:.4f} + {slope:.4f}·√I")
    print(f"  R² = {r_value**2:.4f}")
    predicted = intercept + slope * sqrt_MI
    residuals = sqrt_means - predicted
    print(f"  Residual std: {np.std(residuals):.4f}")
    print(f"  Verdict: {'GOOD' if r_value**2 > 0.7 else 'WEAK CORRELATION'}")

    print(f"\n{'='*80}")
    print("CONCLUSION")
    print(f"{'='*80}")
    print(f"The sqrt constant varies minimally (CV={np.std(sqrt_means)/np.mean(sqrt_means):.4f})")
    print(f"suggesting it may be truly constant or weakly dependent on matrix properties.")


if __name__ == "__main__":
    main()
