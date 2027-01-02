import DetANN.Selection

/-! Sufficient integer budgets for the greedy selection inequality. -/
noncomputable section
open Real
namespace DetANN

theorem log_two_lb : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h
  linarith

theorem charge_bound {n k : ℕ} {a L : ℝ} (ha : 0 ≤ a)
    (hk : 4*n*a + 8*L ≤ k) :
    (1+a)^n / (2:ℝ)^k ≤ exp (-(4*L)) := by
  have h : (1+a)^n ≤ exp (n*a) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp a]) n
  have h2 : (2:ℝ)^k = exp (k * log 2) := by
    rw [exp_nat_mul, exp_log (by norm_num : (0:ℝ)<2)]
  rw [h2, div_le_iff₀ (exp_pos _), ← exp_add]
  have hlog := mul_le_mul_of_nonneg_left log_two_lb (Nat.cast_nonneg (α := ℝ) k)
  have han := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ha
  exact h.trans (exp_le_exp.mpr (by linarith))

theorem budget_lt {H n k l : ℕ} {p a b L : ℝ}
    (hH : (H:ℝ) ≤ exp L) (hL : 1 ≤ L)
    (hp : p ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : 8*L ≤ n*p) (hk : 4*n*a + 8*L ≤ k) (hl : 4*n*b + 8*L ≤ l) :
    budget H n k l p a b < 1 := by
  have he : (1-p)^n ≤ exp (-(8*L)) := by
    calc
      _ ≤ exp (-p)^n := pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-p)]) _
      _ ≤ _ := by rw [← exp_nat_mul, exp_le_exp]; linarith
  have hq : exp (-(3*L)) ≤ 1/4 := by
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (3*L)])
  have h1 : (H:ℝ)^2 * (1-p)^n ≤ 1/4 := by
    calc
      _ ≤ (exp L)^2 * exp (-(8*L)) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hH _) he (pow_nonneg (by linarith) _) (by positivity)
      _ ≤ exp (-(3*L)) := by
        rw [sq, ← exp_add, ← exp_add, exp_le_exp]
        linarith
      _ ≤ _ := hq
  have h2 {r : ℝ} (hr : r ≤ exp (-(4*L))) : (H:ℝ) * r ≤ 1/4 := by
    calc
      _ ≤ (H:ℝ) * exp (-(4*L)) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ ≤ exp L * exp (-(4*L)) := mul_le_mul_of_nonneg_right hH (by positivity)
      _ = exp (-(3*L)) := by rw [← exp_add]; congr 1; ring
      _ ≤ _ := hq
  unfold budget
  linarith [h2 (charge_bound ha hk), h2 (charge_bound hb hl)]

end DetANN
