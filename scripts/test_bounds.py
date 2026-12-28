#!/usr/bin/env python3
"""
Experimental investigation of theoretical bounds for the logboyd zero crossing.

This script tests multiple random matrices and candidate bound formulas to
identify patterns, then provides theoretical justification.
"""

import torch
import numpy as np
from distributions import max_correlation, mutual_information, randomP
from boyd import logboyd
from tqdm import tqdm

torch.set_default_dtype(torch.float64)


def find_zero_crossing(P, alpha_vals, beta_vals):
    """Find points where logboyd ≈ 0 for given P."""
    zero_points = []

    for alpha in alpha_vals:
        for beta in beta_vals:
            try:
                val = logboyd(P, alpha, beta, its=50, batch_size=50, early_stop_on_gt_one=False)
                if abs(val) < 0.01:  # Near zero
                    zero_points.append((alpha, beta))
            except:
                pass

    return np.array(zero_points) if zero_points else np.array([]).reshape(0, 2)


def test_candidate_formulas(P, zero_points):
    """Test various candidate formulas against empirical zero crossing."""
    if len(zero_points) == 0:
        return None

    rho_m = float(max_correlation(P))
    MI = float(mutual_information(P))

    alpha = zero_points[:, 0]
    beta = zero_points[:, 1]

    results = {}

    # Candidate 1: α * β = c * ρ_m²
    if rho_m > 0:
        ab = alpha * beta
        results['α*β / ρ_m²'] = {
            'values': ab / (rho_m**2),
            'mean': np.mean(ab / (rho_m**2)),
            'std': np.std(ab / (rho_m**2)),
            'formula': f'α*β = {np.mean(ab / (rho_m**2)):.3f} * ρ_m²'
        }

    # Candidate 2: (α-1)(β-1) = c * ρ_m²
    if rho_m > 0:
        ab_minus = (alpha - 1) * (beta - 1)
        results['(α-1)(β-1) / ρ_m²'] = {
            'values': ab_minus / (rho_m**2),
            'mean': np.mean(ab_minus / (rho_m**2)),
            'std': np.std(ab_minus / (rho_m**2)),
            'formula': f'(α-1)(β-1) = {np.mean(ab_minus / (rho_m**2)):.3f} * ρ_m²'
        }

    # Candidate 3: α + β = 1 + c * I(X;Y)
    apb = alpha + beta
    results['(α+β-1) / I'] = {
        'values': (apb - 1) / MI if MI > 0 else apb - 1,
        'mean': np.mean((apb - 1) / MI) if MI > 0 else np.mean(apb - 1),
        'std': np.std((apb - 1) / MI) if MI > 0 else np.std(apb - 1),
        'formula': f'α+β = 1 + {np.mean((apb - 1) / MI) if MI > 0 else np.mean(apb - 1):.3f} * I'
    }

    # Candidate 4: √α + √β = constant
    sqrt_sum = np.sqrt(alpha) + np.sqrt(beta)
    results['√α + √β'] = {
        'values': sqrt_sum,
        'mean': np.mean(sqrt_sum),
        'std': np.std(sqrt_sum),
        'formula': f'√α + √β = {np.mean(sqrt_sum):.3f}'
    }

    # Candidate 5: α·β = c * I(X;Y)
    if MI > 0:
        ab = alpha * beta
        results['α*β / I'] = {
            'values': ab / MI,
            'mean': np.mean(ab / MI),
            'std': np.std(ab / MI),
            'formula': f'α*β = {np.mean(ab / MI):.3f} * I'
        }

    return results, rho_m, MI


def main():
    print("=" * 80)
    print("EXPERIMENTAL SEARCH FOR THEORETICAL BOUNDS")
    print("=" * 80)

    # Test on multiple random matrices
    n_matrices = 5
    matrix_size = 4

    alpha_vals = np.linspace(0.5, 2.5, 30)
    beta_vals = np.linspace(0.5, 2.5, 30)

    all_results = []

    for i in tqdm(range(n_matrices), desc="Testing matrices"):
        # Generate random P
        P = randomP(matrix_size, alpha=1.0)

        # Find zero crossing
        zero_points = find_zero_crossing(P, alpha_vals, beta_vals)

        if len(zero_points) > 10:
            result = test_candidate_formulas(P, zero_points)
            if result:
                all_results.append(result)
                print(f"\n{'='*80}")
                print(f"Matrix {i+1}: ρ_m={result[1]:.4f}, I(X;Y)={result[2]:.4f}")
                print(f"{'='*80}")

                results_dict = result[0]
                for name, data in results_dict.items():
                    rel_std = data['std'] / data['mean'] if data['mean'] != 0 else float('inf')
                    print(f"{name:20s}: mean={data['mean']:7.3f}, std={data['std']:7.3f}, rel_std={rel_std:.3f}")
                    print(f"  Formula: {data['formula']}")

    if all_results:
        print(f"\n{'='*80}")
        print("SUMMARY ACROSS ALL MATRICES")
        print(f"{'='*80}")

        # Aggregate statistics
        for key in all_results[0][0].keys():
            means = [r[0][key]['mean'] for r in all_results]
            stds = [r[0][key]['std'] for r in all_results]
            rel_stds = [s/m if m != 0 else float('inf') for s, m in zip(stds, means)]

            print(f"\n{key}:")
            print(f"  Mean of means: {np.mean(means):.3f} ± {np.std(means):.3f}")
            print(f"  Avg relative std: {np.mean(rel_stds):.3f}")
            print(f"  Best candidate: {np.mean(rel_stds) < 0.15}")


if __name__ == "__main__":
    main()
