#!/usr/bin/env python3
"""Test the maximum achievable spectral spread for different matrix sizes."""

import torch
import numpy as np

def spectral_spread(P, eps=1e-12):
    """
    Compute spectral spread: Σᵢ≥₃ σᵢ² / σ₂²
    """
    P_X = P.sum(dim=1)
    P_Y = P.sum(dim=0)

    # Correlation matrix Q = P / √(P_X ⊗ P_Y)
    sqrt_PX = torch.clamp(P_X, min=eps).sqrt().unsqueeze(1)
    sqrt_PY = torch.clamp(P_Y, min=eps).sqrt().unsqueeze(0)
    Q = P / (sqrt_PX * sqrt_PY)

    # Compute singular values
    singular_values = torch.linalg.svdvals(Q)

    if len(singular_values) < 3:
        return 0.0

    sigma2_sq = singular_values[1].item() ** 2
    if sigma2_sq < eps:
        return 0.0

    # Sum of squares of modes 3 and higher
    higher_modes_sq = torch.sum(singular_values[2:] ** 2).item()

    return higher_modes_sq / sigma2_sq

def generate_random_matrix(size):
    """Generate a random probability matrix."""
    # Generate random positive matrix
    M = torch.rand(size, size, dtype=torch.float64) + 0.01
    # Normalize to probability distribution
    P = M / M.sum()
    return P

# Test different matrix sizes
sizes = [3, 4, 5, 7, 10, 15, 20, 30]
n_samples = 1000

print("Maximum Spectral Spread Analysis")
print("=" * 70)
print(f"Sampling {n_samples} random matrices for each size\n")

for size in sizes:
    spreads = []
    for _ in range(n_samples):
        P = generate_random_matrix(size)
        spread = spectral_spread(P)
        spreads.append(spread)

    spreads = np.array(spreads)
    print(f"Size {size:2d}×{size:2d}:")
    print(f"  Mean:   {spreads.mean():6.3f}")
    print(f"  Median: {np.median(spreads):6.3f}")
    print(f"  Max:    {spreads.max():6.3f}")
    print(f"  95th:   {np.percentile(spreads, 95):6.3f}")
    print(f"  99th:   {np.percentile(spreads, 99):6.3f}")
    print()

# Theoretical maximum: for k×k matrix, if all σ₂=σ₃=...=σ_k, then spread = k-2
print("\nTheoretical upper bound (if σ₂=σ₃=...=σ_k):")
for size in sizes:
    print(f"  {size}×{size}: spread ≤ {size-2}")
