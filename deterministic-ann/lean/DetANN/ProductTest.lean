import DetANN.Choose

/-!
Product tests for bounded sums. A greedy assignment need only know
the current value of each partially exposed factor. Updating one
independent coordinate affects one row of the product.
-/
open Finset Real
namespace DetANN

variable {I Ω K : Type*} [DecidableEq I] [Fintype Ω] [Nonempty Ω]

/-- One-sided conditional bounds suffice for deterministic selection. -/
theorem chooseAll_bound (a : Ω) (values : List Ω) (hv : ∀ b, b ∈ values)
    (score : Finset I → (I → Ω) → ℚ)
    (hs : ∀ s x i, i ∉ s →
      mean (fun b => (score (insert i s) (Function.update x i b):ℝ)) ≤ (score s x:ℝ))
    (l : List I) :
    score l.toFinset (chooseAll a values score l) ≤ score ∅ (fun _ => a) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.toFinset_cons,choose_cons]
    split
    next hi => rwa [insert_eq_of_mem (List.mem_toFinset.mpr hi)]
    next hi =>
      let y := chooseAll a values score l
      let g := fun b => score (insert i l.toFinset) (Function.update y i b)
      obtain ⟨b,hb⟩ := exists_le_mean fun b => (g b:ℝ)
      have hh := hb.trans (hs l.toFinset y i (by simpa using hi))
      exact (chooseValue_le a values hv g b).trans ((Rat.cast_le.mp hh).trans ih)

omit [Nonempty Ω] in
theorem mean_change_one [Fintype K] [DecidableEq K] (k : K) (f : K → ℝ)
    (g : Ω → K → ℝ) (hk : mean (fun z => g z k) = f k)
    (h : ∀ z l, l ≠ k → g z l = f l) :
    mean (fun z => ∏ l, g z l) = ∏ l, f l := by
  have he (z : Ω) : ∏ l, g z l = g z k * ∏ l ∈ univ.erase k, f l := by
    rw [← mul_prod_erase _ _ (mem_univ k)]
    exact congrArg (g z k * ·) (prod_congr rfl fun i hi => h z i (mem_erase.mp hi).1)
  simp_rw [he,mean_mul_const,hk,mul_prod_erase _ _ (mem_univ k)]

namespace Blocks
variable [Fintype K]

theorem log_lower {u : ℝ} (hu : -(1/2:ℝ) ≤ u) :
    u - 2*u^2 ≤ log (1+u) := by
  have hp : 0 < 1+u := by linarith
  have hh := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hh
  have he : (1+u)⁻¹ ≤ 1 - u + 2*u^2 := by
    rw [inv_eq_one_div,div_le_iff₀ hp]
    linarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 1+2*u by linarith)]
  linarith

theorem product_pos {α L : ℝ} (hα : 0 < α) (hL : α*L ≤ 1/2)
    (z : K → ℝ) (hz : ∀ i, |z i| ≤ L) :
    0 < ∏ i, (1+α*z i) := by
  apply prod_pos
  intro i _
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp (hz i)).1 hα.le]

/-- If every test costs at most C, a bounded sum cannot exceed its
target. The product is evaluated using only rational operations. -/
theorem product_test {α L β C : ℝ} (hα : 0 < α) (hL : α*L ≤ 1/2)
    (hβ : 4*α*L^2 ≤ β)
    (hc : log C < (Fintype.card K:ℝ)*(α*β/2))
    (z : K → ℝ) (hz : ∀ i, |z i| ≤ L) (hp : ∏ i, (1+α*z i) ≤ C) :
    ∑ i, z i ≤ Fintype.card K * β := by
  have hi (i : K) : -(1/2:ℝ) ≤ α*z i := by
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp (hz i)).1 hα.le]
  have hl (i : K) : α*z i - α*β/2 ≤ log (1+α*z i) := by
    apply le_trans _ (log_lower (hi i))
    have hx : z i ^ 2 ≤ L^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (hz i) 2
    linarith [mul_le_mul_of_nonneg_left hx (sq_nonneg α),mul_le_mul_of_nonneg_left hβ hα.le]
  have h := (log_le_log (product_pos hα hL z hz) hp).trans_lt hc
  rw [log_prod (fun i _ => (show 0 < 1+α*z i by linarith [hi i]).ne')] at h
  have he := (sum_le_sum (s := univ) (fun i _ => hl i)).trans_lt h
  rw [sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at he
  apply le_of_mul_le_mul_left _ hα
  linarith

end Blocks
end DetANN
