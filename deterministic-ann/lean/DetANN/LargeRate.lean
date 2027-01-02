import DetANN.LargeCost

/-!
Absorb the costs of all block levels. The guarded scan for extremely
large dimension has the same asymptotic bounds because D then
dominates every fixed power of n.
-/
noncomputable section
open Real Filter Topology DetANN.Blocks DetANN.Sizes
namespace DetANN.Large

variable {n D p r : ℕ} {η c b : ℝ}

theorem log_factor (t : ℕ) (ht : 0 < t) :
    log (factor (power t)) ≤ 3000 * (t:ℝ)^2 := by
  have hp : (power t:ℝ) ≤ t := by exact_mod_cast Nat.div_le_self t 192
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  have hl : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [factor_formula,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  apply le_trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hl)
  push_cast
  nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hp 2]

theorem factor_small (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (factor (power (scale n)):ℝ) ≤ (n:ℝ)^η := by
  have hr := ((pow_ratio (by decide : 2 < 100)).const_mul 3000).eventually_lt_const
    (show (3000:ℝ)*0 < η by simpa)
  filter_upwards [scale_top.eventually hr,scale_top.eventually (eventually_gt_atTop (0:ℕ)),
    eventually_gt_atTop (0:ℕ)] with n hh ht hn
  have hp : 0 < (factor (power (scale n)):ℝ) := by
    rw [factor_formula]
    exact_mod_cast Nat.two_pow_pos _
  rw [← log_le_log_iff hp (by positivity),log_rpow (by positivity)]
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)] at hh
  exact (log_factor _ ht).trans (hh.le.trans
    (mul_le_mul_of_nonneg_left (scale_lower hn) hη.le))

theorem enough_scale (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, 4 ≤ η*size (power (scale n)) := by
  have hh := dominates (4/η) (by positivity) 0
  filter_upwards [scale_top.eventually hh] with n he
  rw [pow_zero,mul_one,div_le_iff₀ hη,mul_comm] at he
  exact he

theorem huge (hn : 0 < n) (hn' : n ≤ 2^size p) (hD : 2^((size p)^2) < D)
    (hη : 0 < η) (h : 4 ≤ η*size p) :
    8*(n:ℝ) ≤ ((n:ℝ)*D)^η := by
  have hd : 0 < D := (Nat.two_pow_pos _).trans hD
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 1 ≤ (size p:ℝ) := by exact_mod_cast size_pos p
  have hl := log_le_log (show (0:ℝ) < n by positivity)
    (by exact_mod_cast hn' : (n:ℝ) ≤ (2:ℝ)^size p)
  have hu := log_le_log (show (0:ℝ) < (2:ℝ)^((size p)^2) by positivity)
    (by exact_mod_cast hD.le : (2:ℝ)^((size p)^2) ≤ (D:ℝ))
  rw [log_pow] at hl
  rw [log_pow,Nat.cast_pow] at hu
  rw [← log_le_log_iff (by positivity) (by positivity),log_rpow (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    show (8:ℝ) = 2^3 by norm_num,log_pow]
  have hv := mul_le_mul_of_nonneg_right h
    (show 0 ≤ (size p:ℝ)*log 2 by have := log_two_strict; positivity)
  have hb := mul_le_mul_of_nonneg_right hp (show 0 ≤ log 2 by linarith [log_two_strict])
  push_cast
  linarith [mul_le_mul_of_nonneg_left hu hη.le, mul_nonneg hη.le (log_nonneg hn₁)]

theorem grow (hη : 0 < η) (hn : 0 < n) (hd : 0 < D) (r : ℕ)
    (hf : (factor p:ℝ) ≤ (n:ℝ)^(η/2)) {x : ℝ} (hx : 0 ≤ x) (b : ℝ) :
    factor p * (x + (n:ℝ)^(b+η/2)*r) ≤
      ((n:ℝ)*D)^η * (x + (n:ℝ)^b*r) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hd' : 1 ≤ (D:ℝ) := by exact_mod_cast hd
  have h₁ : 1 ≤ (n:ℝ)^(η/2) := one_le_rpow hn' (by linarith)
  have h₂ : (n:ℝ)^η ≤ ((n:ℝ)*D)^η :=
    rpow_le_rpow (by positivity) (le_mul_of_one_le_right (by positivity) hd') hη.le
  apply le_trans _ (mul_le_mul_of_nonneg_right h₂ (by positivity))
  rw [rpow_add (by positivity),show (n:ℝ)^η = (n:ℝ)^(η/2)*(n:ℝ)^(η/2) by
    rw [← rpow_add (by positivity),add_halves]]
  apply le_trans (mul_le_mul_of_nonneg_right hf (by positivity))
  rw [mul_assoc ((n:ℝ)^(η/2)) ((n:ℝ)^(η/2))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add,mul_right_comm ((n:ℝ)^b) _ (r:ℝ),mul_comm _ ((n:ℝ)^(η/2))]
  exact add_le_add_left (le_mul_of_one_le_left hx h₁) _

theorem eventual_cut (hc : 1 < c) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ mesh (1-1/c) (scale n) := by
  have ha := (angle_range hc rfl).1
  have h := (pow_top (by decide : 2 ≠ 0)).eventually (eventually_ge_atTop (2/(1-1/c)))
  filter_upwards [scale_top.eventually h] with n hn
  apply Nat.le_floor
  rw [div_le_iff₀ ha,mul_comm] at hn
  exact_mod_cast hn

end DetANN.Large
