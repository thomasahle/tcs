# Theoretical Analysis of the Zero Crossing Bound

## Problem Statement

We seek to characterize the boundary where:
```
inf_T [ D(T||P) - α·D(T_X||P_X) - β·D(T_Y||P_Y) ] = 0
```

## Experimental Findings

Testing across multiple random matrices P, we found:
- **Best approximation**: √α + √β ≈ c (where c ≈ 1.59)
- **Relative standard deviation**: 0.048 (very stable)
- Other candidates tested: α·β/ρ_m², (α+β-1)/I, etc. all had much higher variance

## Theoretical Framework

### Lower Bound: α + β = 1

From boyd.py comment: "for r+s <= 1 we can always pick f=g=1 to get 0, so the minimum is 0"

This means:
- When α + β ≤ 1, the objective can always achieve 0
- Therefore α + β = 1 is a **lower bound** on the zero crossing curve

### Upper Bound: √α + √β = c

The empirical observation suggests:
```
√α + √β ≈ 1.593
```

#### Potential Theoretical Approaches:

**1. Hölder's Inequality Approach**

The square root relationship suggests a connection to L² norms or Cauchy-Schwarz inequality.

For the optimization problem:
```
inf_T [ D(T||P) - α·D(T_X||P_X) - β·D(T_Y||P_Y) ]
```

At the zero crossing, there exists T* such that:
```
D(T*||P) = α·D(T*_X||P_X) + β·D(T*_Y||P_Y)
```

**2. Variational Characterization**

The first-order optimality condition for T* gives:
```
∇_T [ D(T||P) - α·D(T_X||P_X) - β·D(T_Y||P_Y) ] = 0
```

This leads to a relationship between the marginals and the joint distribution.

**3. Information-Theoretic Inequalities**

Consider the decomposition:
```
D(T||P) = I(X;Y)_T + D(T_X||P_X) + D(T_Y||P_Y) - I(X;Y)_P
```

where I(X;Y)_T is the mutual information under T.

Substituting into the objective:
```
I(X;Y)_T + (1-α)D(T_X||P_X) + (1-β)D(T_Y||P_Y) - I(X;Y)_P
```

At zero crossing:
```
I(X;Y)_T + (1-α)D(T_X||P_X) + (1-β)D(T_Y||P_Y) = I(X;Y)_P
```

**4. Lagrange Duality**

The problem can be reformulated as:
```
min_T D(T||P)
s.t. D(T_X||P_X) = δ_X
     D(T_Y||P_Y) = δ_Y
```

The Lagrange multipliers would be α and β, giving:
```
L = D(T||P) - α·D(T_X||P_X) - β·D(T_Y||P_Y)
```

The relationship √α + √β ≈ const suggests the trade-off curve in (δ_X, δ_Y) space has a specific geometric structure.

**5. Connection to f-divergences**

The KL divergence is a special case of f-divergences. The square root relationship might emerge from:
- The generator function f(t) = t log t
- Second-order approximations
- Connections to χ² divergence or Hellinger distance

## Next Steps for Rigorous Proof

1. **Compute the optimal T*** explicitly for simple cases (e.g., 2×2 matrices)
2. **Analyze the Lagrangian** and derive the relationship between α, β, and the optimal T*
3. **Use convex duality** to relate α, β to the marginal constraints
4. **Check limiting cases**:
   - What happens as α → ∞ or β → ∞?
   - What about symmetric case α = β?
5. **Look for connections** to existing information geometry results

## Conjecture

**Conjecture**: The zero crossing satisfies:
```
√α + √β = √(2 + 2I(X;Y)_P)
```

or a similar formula involving the mutual information or maximal correlation of P.

This would explain:
- Why the constant varies slightly between matrices (depends on I(X;Y))
- The square root relationship (geometric mean structure)
- The stability across different P matrices (normalized by intrinsic properties of P)

## References to Investigate

- Boyd & Vandenberghe: Convex Optimization (Lagrange duality)
- Cover & Thomas: Elements of Information Theory (f-divergences)
- Amari: Information Geometry (natural gradient, dual connections)
- Sason & Verdú: f-divergence inequalities
