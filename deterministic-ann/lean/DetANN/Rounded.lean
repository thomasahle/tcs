import DetANN.Shrink

/-!
The degree and sample budgets use rational powers of 1+1/t. The
input ratio and correlation use a common mesh so that rounding
toward zero preserves both endpoint inequalities.
-/
noncomputable section
open Real Filter Topology
namespace DetANN.Sizes

variable {a γ : ℝ} {t : ℕ}

theorem energy_lim (h : Target a γ) :
    Tendsto (fun t => energy (cutoff a t) (rounded γ t)) atTop (𝓝 (energy a γ)) := by
  have ha := cutoff_lim h.pos.le
  have hg := rounded_lim h.gamma.le
  exact ((tendsto_const_nhds.add (hg.pow 2)).sub ((ha.const_mul 2).mul hg)).div
    (tendsto_const_nhds.sub (ha.pow 2)) h.denom.ne'

theorem gap_ok (ha : Target a γ) : 4 ≤ gap γ ∧ 4 ≤ gap γ * γ := by
  have hg := ha.gamma
  unfold gap
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  · rw [add_mul, div_mul_cancel₀ _ hg.ne']
    linarith

theorem gap_lim (ha : Target a γ) :
    Tendsto (fun t => gap (rounded γ t)) atTop (𝓝 (gap γ)) :=
  tendsto_const_nhds.add (tendsto_const_nhds.div (rounded_lim ha.gamma.le) ha.gamma.ne')

theorem round_budget (h : Target (cutoff a t) (rounded γ t)) :
    reach a γ t ^ 2 / 2 + 4*reach a γ t + 2 ≤ logBudget a γ t := by
  let C := gap (rounded γ t)
  let E := energy (cutoff a t) (rounded γ t)
  have hc : 0 ≤ C := le_trans (by norm_num) (gap_ok h).1
  have he : 1 ≤ E := h.energy
  have he' : 0 ≤ E := by linarith
  have ht : 0 ≤ threshold t := by unfold threshold; positivity
  have hh : threshold t ≤ 2*(t:ℝ)^2 := by
    unfold threshold
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)])
      (by positivity)
  have hs : √E ≤ E := by nlinarith [sq_sqrt he',mul_le_mul_of_nonneg_left he he']
  have hl : reach a γ t ≤ (2*(t:ℝ)^2 + C)*E :=
    mul_le_mul (add_le_add_left hh C) hs (sqrt_nonneg _) (by positivity)
  have hq : reach a γ t ^ 2 / 2 ≤ E * ((t:ℝ)^4 + 2*C*(t:ℝ)^2 + C^2) := by
    change ((threshold t + C)*√E)^2 / 2 ≤ _
    rw [mul_pow,sq_sqrt he',mul_comm, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ he'
    nlinarith [threshold_sq t,mul_le_mul_of_nonneg_right hh hc]
  change _ ≤ E * ((t:ℝ)^4 + (2*C+8)*(t:ℝ)^2 + C^2 + 4*C + 2)
  linarith

theorem exp_sandwich (ht : 0 < t) :
    (t:ℝ)*log (1+1/(t:ℝ)) ≤ 1 ∧ 1 ≤ ((t:ℝ)+1)*log (1+1/(t:ℝ)) := by
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have hp : (0:ℝ) < t := by positivity
  have hh := log_gap (by positivity : 0 < 1/(t:ℝ))
    ((one_div_le_one_div_of_le zero_lt_one ht').trans_eq (div_one (1:ℝ)))
  constructor
  · apply (mul_le_mul_of_nonneg_left (hh.2.trans (sub_le_self _ (by positivity))) hp.le).trans
    rw [mul_one_div,div_self hp.ne']
  · apply le_trans _ (mul_le_mul_of_nonneg_left hh.1 (by positivity))
    field_simp
    linarith

theorem sufficient_draws (h : Target (cutoff a t) (rounded γ t)) (ht : 0 < t) :
    8 * (maps t:ℝ) ≤ (draws a γ t:ℝ) * success a γ t := by
  have hlog : reach a γ t ^ 2 / 2 + 4*reach a γ t + 2 ≤ log (inflation a γ t) := by
    rw [inflation,log_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm ((t:ℝ)+1),
      mul_assoc]
    exact ((round_budget h).trans (Nat.le_ceil _)).trans
      (le_mul_of_one_le_right (by positivity) (exp_sandwich ht).2)
  have hi : 0 < inflation a γ t := by unfold inflation; positivity
  have he : 1 ≤ inflation a γ t * lowerHit (reach a γ t) := by
    rw [lowerHit,← exp_log hi,← exp_add,one_le_exp_iff]
    linarith
  have hT : 16*(maps t:ℝ)*inflation a γ t ≤ (draws a γ t:ℝ) := Nat.le_ceil _
  unfold success
  apply le_trans _ (mul_le_mul_of_nonneg_right hT (by unfold lowerHit; positivity))
  linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (maps t))]

theorem hit_upper (w : ℝ) (ht : 0 < t) :
    exp (-((rounded w t*threshold t)^2/2)) ≤ hitBound w t := by
  have he : (rounded w t*threshold t)^2/2 = (mesh w t:ℝ)^2 := by
    rw [mul_pow,mul_div_assoc,threshold_sq,rounded]
    field_simp
  have hp : 0 < hitBound w t := by unfold hitBound; positivity
  rw [← log_le_log_iff (exp_pos _) hp, log_exp,he,hitBound,one_div,log_inv,
    log_pow,Nat.cast_mul,Nat.cast_pow,neg_le_neg_iff,mul_comm (t:ℝ),mul_assoc]
  exact mul_le_of_le_one_right (sq_nonneg _) (exp_sandwich ht).1

theorem budget_lim (h : Target a γ) :
    Tendsto (fun t : ℕ => logBudget a γ t / (t:ℝ)^4) atTop (𝓝 (energy a γ)) := by
  have hg := gap_lim h
  have h₁ := ((hg.const_mul 2).add_const 8).mul (pow_ratio (by decide : 2 < 4))
  have h₂ := (((hg.pow 2).add (hg.const_mul 4)).add_const 2).div_atTop (pow_top (by decide : 4 ≠ 0))
  have hh := (energy_lim h).mul (((tendsto_const_nhds (x := (1:ℝ))).add h₁).add h₂)
  rw [mul_zero,add_zero,add_zero,mul_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
  unfold logBudget
  dsimp only
  field_simp
  ring

theorem integer_budget_lim (h : Target a γ) :
    Tendsto (fun t : ℕ => (⌈logBudget a γ t⌉₊:ℝ) / (t:ℝ)^4) atTop (𝓝 (energy a γ)) := by
  have hh := (budget_lim h).add
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (pow_top (by decide : 4 ≠ 0)))
  rw [add_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (budget_lim h) hh
  · filter_upwards with t
    exact div_le_div_of_nonneg_right (Nat.le_ceil _) (by positivity)
  · filter_upwards [cutoff_target h] with t ht
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply (Nat.ceil_lt_add_one _).le
    have hc : 0 ≤ gap (rounded γ t) := le_trans (by norm_num) (gap_ok ht).1
    have he : 0 ≤ energy (cutoff a t) (rounded γ t) := zero_le_one.trans ht.energy
    unfold logBudget
    dsimp only
    positivity

theorem inflation_rate (h : Target a γ) : Rate 4 (inflation a γ) (energy a γ) := by
  have hs := shrink_rate.limit.neg
  have h₁ := (tendsto_const_nhds (x := (1:ℝ))).add
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop cast_top)
  have hh := ((hs.mul h₁).mul (integer_budget_lim h))
  norm_num only [neg_neg,add_zero,one_mul] at hh
  refine ⟨by decide,Eventually.of_forall (fun t => by unfold inflation; positivity),
    hh.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
  rw [shrink_log ht,inflation,log_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

theorem hit_rate {w : ℝ} (hw : 0 ≤ w) : Rate 4 (hitBound w) (-(w^2)) := by
  have hh := shrink_rate.limit.mul ((rounded_lim hw).pow 2)
  rw [neg_one_mul] at hh
  refine ⟨by decide,Eventually.of_forall (fun t => by unfold hitBound; positivity),
    hh.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
  rw [shrink_log ht,hitBound,one_div,one_div,log_inv,log_pow,Nat.cast_mul,Nat.cast_pow,rounded]
  field_simp

end DetANN.Sizes
