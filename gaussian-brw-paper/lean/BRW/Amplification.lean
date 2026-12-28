import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity

namespace GaussianBRW

/-! Exact independent-table amplification. -/

theorem failure_power_le_exp
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (R : ℕ) :
    (1 - p) ^ R ≤ Real.exp (-(R : ℝ) * p) := by
  have hbase : 1 - p ≤ Real.exp (-p) := Real.one_sub_le_exp_neg p
  have hbase_nonneg : 0 ≤ 1 - p := by linarith
  have hpow : (1 - p) ^ R ≤ (Real.exp (-p)) ^ R := by
    exact pow_le_pow_left₀ hbase_nonneg hbase R
  calc
    (1 - p) ^ R ≤ (Real.exp (-p)) ^ R := hpow
    _ = Real.exp (-(R : ℝ) * p) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

theorem amplified_success_lower_bound
    (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (R : ℕ) :
    1 - (1 - p) ^ R ≥ 1 - Real.exp (-(R : ℝ) * p) := by
  have h := failure_power_le_exp p hp hp1 R
  linarith

end GaussianBRW
