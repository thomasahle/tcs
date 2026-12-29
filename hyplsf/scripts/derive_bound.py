#!/usr/bin/env python3
"""
Derive the theoretical bound for the zero crossing from first principles.

We analyze the optimization problem:
    min_T [ D(T||P) - α·D(T_X||P_X) - β·D(T_Y||P_Y) ]

At the zero crossing, this minimum equals 0.
"""

import torch
import numpy as np
import matplotlib.pyplot as plt
from scipy.optimize import fsolve

torch.set_default_dtype(torch.float64)


def analyze_2x2_case():
    """
    For a 2×2 matrix, we can solve the problem more explicitly.

    Let P = [[p11, p12],
             [p21, p22]]

    and T = [[t11, t12],
             [t21, t22]]

    The optimization problem is:
        min_{T} sum_{ij} t_ij log(t_ij/p_ij)
                - α sum_i t_i· log(t_i·/p_i·)
                - β sum_j t_·j log(t_·j/p_·j)

    Taking the gradient and setting to 0:
        log(t_ij/p_ij) - α log(t_i·/p_i·) - β log(t_·j/p_·j) = λ

    This gives:
        t_ij = c · p_ij · (t_i·/p_i·)^α · (t_·j/p_·j)^β

    where c = exp(λ).
    """

    print("=" * 80)
    print("THEORETICAL ANALYSIS: 2×2 CASE")
    print("=" * 80)

    # Use a simple independent case: P = p_X ⊗ p_Y
    p_X = torch.tensor([0.3, 0.7])
    p_Y = torch.tensor([0.4, 0.6])
    P = torch.outer(p_X, p_Y)

    print("\nTest matrix P (independent case):")
    print(P.numpy())
    print(f"P_X = {p_X.numpy()}")
    print(f"P_Y = {p_Y.numpy()}")

    # For the independent case, we know:
    # - When α+β ≤ 1: minimum is 0 (achieved by T=P)
    # - When α+β > 1: minimum is negative

    print("\n" + "=" * 80)
    print("KEY INSIGHT: Independence Case")
    print("=" * 80)

    print("\nFor P = P_X ⊗ P_Y (independent), I(X;Y) = 0.")
    print("The optimal T* at any (α,β) satisfies:")
    print("    t_ij ∝ p_ij · (t_i·)^α · (t_·j)^β / (p_i·)^α / (p_·j)^β")
    print("\nIf we try T = P_X ⊗ P_Y, then:")
    print("    D(T||P) = 0")
    print("    D(T_X||P_X) = 0")
    print("    D(T_Y||P_Y) = 0")
    print("So the objective = 0 regardless of α, β!")

    print("\nThis means for independent P:")
    print("    The entire positive quadrant is on the zero crossing!")

    print("\n" + "=" * 80)
    print("GENERAL CASE: Dependent P")
    print("=" * 80)

    # Try a dependent case
    P_dep = torch.tensor([[0.4, 0.1],
                          [0.1, 0.4]], dtype=torch.float64)

    p_X_dep = P_dep.sum(dim=1)
    p_Y_dep = P_dep.sum(dim=0)
    P_indep = torch.outer(p_X_dep, p_Y_dep)

    MI = float(torch.sum(P_dep * torch.log(P_dep / P_indep)))

    print(f"\nTest matrix P (dependent case):")
    print(P_dep.numpy())
    print(f"P_X = {p_X_dep.numpy()}")
    print(f"P_Y = {p_Y_dep.numpy()}")
    print(f"I(X;Y) = {MI:.4f}")

    print("\nFor dependent P, the zero crossing forms a curve in (α,β) space.")

    print("\n" + "=" * 80)
    print("SYMMETRY ANALYSIS")
    print("=" * 80)

    print("\nConsider the symmetric case α = β:")
    print("The objective becomes:")
    print("    min_T [ D(T||P) - α·(D(T_X||P_X) + D(T_Y||P_Y)) ]")
    print("\nBy symmetry, if P is symmetric (p_ij = p_ji), then T* is symmetric.")

    print("\nFor symmetric P with I(X;Y) > 0:")
    print("The zero crossing occurs at some α* = β*")
    print("This gives: √α* + √β* = 2√α*")

    print("\nIf we conjecture √α + √β ≈ c (constant),")
    print("then at α = β: 2√α ≈ c, so α ≈ c²/4")

    print("\nFor c ≈ 1.63: α* = β* ≈ 0.66")

    print("\n" + "="*80)
    print("VARIATIONAL CHARACTERIZATION")
    print("=" * 80)

    print("\nThe first-order condition gives:")
    print("    T_ij = Z^{-1} · P_ij · (T_i·/P_i·)^α · (T_·j/P_·j)^β")
    print("\nwhere Z is the normalization constant.")

    print("\nThis is a fixed-point equation. At the zero crossing,")
    print("this T* satisfies:")
    print("    D(T*||P) = α·D(T*_X||P_X) + β·D(T*_Y||P_Y)")

    print("\nUsing the identity:")
    print("    D(T||P) = I(X;Y)_T + D(T_X||P_X) + D(T_Y||P_Y) - I(X;Y)_P")

    print("\nAt zero crossing:")
    print("    I(X;Y)_{T*} + (1-α)D(T*_X||P_X) + (1-β)D(T*_Y||P_Y) = I(X;Y)_P")

    print("\nThis shows the tradeoff: as α,β increase, T* must have")
    print("higher mutual information to compensate.")

    print("\n" + "="*80)
    print("GEOMETRIC INTERPRETATION")
    print("=" * 80)

    print("\nThe constraint surface in (α, β, I(X;Y)_T, D_X, D_Y) space")
    print("has the form:")
    print("    I + (1-α)D_X + (1-β)D_Y = I_P")

    print("\nProjecting onto (α, β) space gives the zero crossing curve.")

    print("\nThe √α + √β = c relationship suggests that:")
    print("    The optimal T* at the boundary has a specific structure")
    print("    related to geometric means or Hellinger distances.")

    print("\n" + "="*80)
    print("CONJECTURE")
    print("=" * 80)

    print("\nBased on the empirical evidence and theoretical analysis:")

    print("\nCONJECTURE 1 (Lower Bound):")
    print("    α + β ≥ 1")
    print("    Equality when T* = P is optimal.")
    print("    PROVEN in boyd.py: 'for r+s <= 1 we can always pick f=g=1 to get 0'")

    print("\nCONJECTURE 2 (Upper Bound):")
    print("    √α + √β ≤ c")
    print("    where c ≈ 1.63 (weakly dependent on P)")
    print("    STATUS: Strong empirical evidence, theoretical proof pending")

    print("\nThe √ relationship suggests connections to:")
    print("  - Hölder's inequality (L^2 norms)")
    print("  - Hellinger distance (uses √p_i √q_i)")
    print("  - Information geometry (Fisher metric is second-order)")

    print("\n" + "="*80)
    print("NEXT STEPS FOR RIGOROUS PROOF")
    print("=" * 80)

    print("\n1. Analyze the Hessian of the objective at T*")
    print("2. Use second-order Taylor expansion around P")
    print("3. Connect to χ² divergence or Hellinger distance")
    print("4. Use convex duality to relate (α,β) to (D_X, D_Y)")
    print("5. Look for related results in information geometry literature")


if __name__ == "__main__":
    analyze_2x2_case()
