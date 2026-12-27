import Std.Tactic

/-- The number of ordered pairs obtained by choosing a common prefix of depth
`i` and two suffixes of length `k-i` is `B^(2*k-i)`.  This is the exact
combinatorial identity used in the BRW second-moment decomposition. -/
theorem prefix_pair_power (B k i : Nat) (hi : i ≤ k) :
    B ^ i * (B ^ (k - i)) ^ 2 = B ^ (2 * k - i) := by
  rw [← Nat.pow_mul, ← Nat.pow_add]
  congr 1
  omega

/-- At criticality the factor from the pair count and the two continuation
rates cancels.  This is the exponent bookkeeping in the second-moment proof,
expressed for natural exponents. -/
theorem critical_pair_power (B k i : Nat) (hi : i ≤ k) :
    B ^ (2 * k - i) * B ^ i = B ^ (2 * k) := by
  rw [← Nat.pow_add]
  congr 1
  omega
