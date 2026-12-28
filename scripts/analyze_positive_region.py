#!/usr/bin/env python3
"""
Analyze why the objective can be positive for large α, β.
"""

import torch
import numpy as np
from boyd import logboyd
from distributions import mutual_information

torch.set_default_dtype(torch.float64)


def analyze_positive_region():
    print("=" * 80)
    print("WHY CAN THE OBJECTIVE BE POSITIVE?")
    print("=" * 80)

    # Create a dependent distribution
    P = torch.tensor([[0.4, 0.1],
                      [0.1, 0.4]], dtype=torch.float64)

    P_X = P.sum(dim=1)
    P_Y = P.sum(dim=0)
    MI = mutual_information(P)

    print(f"\nTest matrix P:")
    print(P.numpy())
    print(f"P_X = {P_X.numpy()}")
    print(f"P_Y = {P_Y.numpy()}")
    print(f"I(X;Y) = {MI:.4f}")

    # Test at a few points
    test_points = [
        (0.5, 0.5, "α+β=1 (boundary)"),
        (1.0, 1.0, "α=β=1"),
        (2.0, 2.0, "α=β=2 (large penalties)"),
        (5.0, 5.0, "α=β=5 (very large penalties)"),
    ]

    print("\n" + "=" * 80)
    print("OBJECTIVE VALUES AT DIFFERENT (α, β)")
    print("=" * 80)

    for alpha, beta, desc in test_points:
        try:
            value = logboyd(P, alpha, beta, its=100, batch_size=100, early_stop_on_gt_one=False)
            print(f"\n{desc}:")
            print(f"  (α, β) = ({alpha}, {beta})")
            print(f"  Objective = {value:.6f}")

            if value > 0:
                print(f"  → POSITIVE: The optimal T cannot achieve 0")
                print(f"            (Heavy marginal penalties force T ≈ P_X⊗P_Y)")
            elif abs(value) < 0.01:
                print(f"  → ZERO: The optimal T can exactly balance the terms")
            else:
                print(f"  → NEGATIVE: The optimal T can achieve better than 0")
        except Exception as e:
            print(f"\n{desc}: ERROR - {e}")

    print("\n" + "=" * 80)
    print("INTERPRETATION")
    print("=" * 80)

    print("""
When α and β are large:
  1. The penalties α·D(T_X||P_X) and β·D(T_Y||P_Y) dominate
  2. The optimizer is forced to choose T_X ≈ P_X and T_Y ≈ P_Y
  3. But if P has correlation (I(X;Y) > 0), this forces T toward independence
  4. The product distribution T ≈ P_X ⊗ P_Y has D(T||P) ≈ I(X;Y)_P > 0
  5. Therefore: inf_T [...] > 0 for large α, β

This explains why the contour plot shows POSITIVE values in the upper-right
region, even though the lower-left region (small α, β) can achieve NEGATIVE
values.

The WHITE LINE (zero crossing) is the boundary between these two regimes:
  - Below/left: can achieve negative values
  - Above/right: can only achieve positive values
    """)

    print("\n" + "=" * 80)
    print("ASYMPTOTIC BEHAVIOR")
    print("=" * 80)

    print("""
As α, β → ∞:
  The optimal T* is forced to satisfy T*_X = P_X and T*_Y = P_Y
  The unique distribution with these marginals that minimizes D(T||P) is:

  If P = P_X ⊗ P_Y (independent): T* = P, objective → 0
  If P ≠ P_X ⊗ P_Y (dependent): T* → P_X ⊗ P_Y, objective → I(X;Y)_P > 0

So the positive region makes perfect sense!
    """)


if __name__ == "__main__":
    analyze_positive_region()
