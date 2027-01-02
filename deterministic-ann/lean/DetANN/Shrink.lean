import DetANN.Parameters

/-!
The shrink factor is rational. Its negative logarithm is asymptotic to
h, but the gap from h is large enough that deletion is negligible on
the scale of every fixed cap rate. A square root gives a convenient
strict upper estimate without a Taylor series.
-/
noncomputable section
open Real Filter Topology
namespace DetANN.Sizes

theorem log_gap {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1) :
    x/(1+x) ≤ log (1+x) ∧ log (1+x) ≤ x - x^2/9 := by
  have hp : 0 < 1+x := by linarith
  constructor
  · have hh := log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [log_inv, inv_eq_one_div] at hh
    have he : x/(1+x) = 1-1/(1+x) := by field_simp; ring
    linarith
  · let y := √(1+x)
    have hy : 0 < y := sqrt_pos_of_pos hp
    have hs : y^2 = 1+x := sq_sqrt hp.le
    have hu : y ≤ 2 := by nlinarith
    have hl : 1 ≤ y := by nlinarith
    have h₁ : x ≤ 3*(y-1) := by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
    have h₂ : x^2 ≤ (3*(y-1))^2 := pow_le_pow_left₀ hx.le h₁ 2
    rw [← hs, log_pow]
    norm_num
    nlinarith [log_le_sub_one_of_pos hy]

theorem shrink_log {t : ℕ} (ht : 0 < t) :
    log (shrink t) / (t:ℝ)^4 = -((t:ℝ)*log (1+1/(t:ℝ))) := by
  unfold shrink h
  rw [one_div, log_inv, log_pow, Nat.cast_mul, Nat.cast_pow]
  field_simp

theorem shrink_gap {t : ℕ} (ht : 0 < t) :
    -1 ≤ log (shrink t) / (t:ℝ)^4 ∧
    log (shrink t) / (t:ℝ)^4 ≤ -1 + 1/(t:ℝ) ∧
    - (log (shrink t) / (t:ℝ)^4) ≤ 1 - 1/(9*(t:ℝ)) := by
  rw [shrink_log ht, neg_neg]
  have h1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hp : (0:ℝ) < t := by linarith
  have h0 := log_gap (by positivity : 0 < 1/(t:ℝ)) (one_div_le_one_div_of_le zero_lt_one h1
    |>.trans_eq (div_one (1:ℝ)))
  have hlo := mul_le_mul_of_nonneg_left h0.1 hp.le
  have hhi := mul_le_mul_of_nonneg_left h0.2 hp.le
  have h₁ : (t:ℝ) * (1/(t:ℝ) / (1 + 1/(t:ℝ))) = 1 - 1/(t+1:ℝ) := by
    field_simp
    ring
  have h₂ : (t:ℝ) * (1/t - (1/(t:ℝ))^2/9) = 1 - 1/(9*(t:ℝ)) := by
    field_simp
  have he := one_div_le_one_div_of_le hp (by linarith : (t:ℝ) ≤ t+1)
  have he' : 0 ≤ 1/(9*(t:ℝ)) := by positivity
  exact ⟨by linarith, by linarith, by linarith⟩

theorem shrink_rate : Rate 4 shrink (-1) := by
  refine ⟨by decide,Eventually.of_forall shrink_pos,?_⟩
  have hz : Tendsto (fun t : ℕ => -1 + 1/(t:ℝ)) atTop (𝓝 (-1)) := by
    simpa using (tendsto_const_nhds (x := (-1:ℝ))).add
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop cast_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht using (shrink_gap ht).1
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht using (shrink_gap ht).2.1

def discarded (t : ℕ) := loss (t^2) (threshold t) (8*tol t) (shrink t)

theorem discarded_pos (t : ℕ) : 0 < discarded t := by
  have := shrink_pos t
  unfold discarded loss
  positivity

theorem discarded_log {t : ℕ} (ht : 0 < t) :
    log (discarded t) / (t:ℝ)^4 =
    log 2 / (t:ℝ)^4 +
      (t:ℝ)^2 * (-(log (shrink t) / (t:ℝ)^4) - 1/(1+8/(t:ℝ)^2)) := by
  have hs := shrink_pos t
  unfold discarded loss tol
  rw [log_div (by positivity) (by positivity), log_exp, log_div (by positivity) (by positivity),
    log_pow, Nat.cast_pow, show threshold t ^ 2 = 2*(t:ℝ)^4 by linarith [threshold_sq t]]
  field_simp
  ring

theorem discarded_le {t : ℕ} (ht : 0 < t) :
    log (discarded t) / (t:ℝ)^4 ≤ log 2 / (t:ℝ)^4 + 8 - (t:ℝ)/9 := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hh : 1-8/(t:ℝ)^2 ≤ 1/(1+8/(t:ℝ)^2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (8/(t:ℝ)^2)]
  rw [discarded_log ht]
  calc
    _ ≤ log 2 / (t:ℝ)^4 +
        (t:ℝ)^2 * ((1-1/(9*(t:ℝ))) - (1-8/(t:ℝ)^2)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left
        (sub_le_sub (shrink_gap ht).2.2 hh) (sq_nonneg _)) _
    _ = _ := by field_simp; ring

/-- Deletion is smaller than every positive sequence of finite cap rate. -/
theorem discarded_small {f : ℕ → ℝ} {a : ℝ} (hf : Rate 4 f a) :
    ∀ᶠ t in atTop, discarded t < f t := by
  have hz := (tendsto_const_nhds (x := log 2)).div_atTop (pow_top (by decide : 4 ≠ 0))
  filter_upwards [eventually_gt_atTop (0:ℕ),hf.pos,hf.limit.eventually_const_lt
    (by linarith : a-1 < a),hz.eventually_lt_const zero_lt_one,
    cast_top.eventually (eventually_gt_atTop (90 - 9*a))] with t ht hp hl h₁ h₂
  apply (log_lt_log_iff (discarded_pos t) hp).mp
  rw [← div_lt_div_iff_of_pos_right (by positivity : 0 < (t:ℝ)^4)]
  linarith [discarded_le ht]

end DetANN.Sizes
