import DetANN.Shrink

/-!
The joint lower estimate has logarithmic rate -J. Deleting the heavy
tapes costs less than half this lower estimate. At either endpoint of
the curve the ceiling rule still yields a zero rate for one degree.
-/
noncomputable section
open Real Filter Topology
namespace DetANN.Sizes

variable {a γ : ℝ}

theorem energy_lim (h : Target a γ) :
    Tendsto (fun t => energy (cutoff a t) γ) atTop (𝓝 (energy a γ)) := by
  have ha := cutoff_lim a
  exact ((tendsto_const_nhds (x := 1+γ^2)).sub ((ha.const_mul 2).mul_const γ)).div
    (tendsto_const_nhds.sub (ha.pow 2)) h.denom.ne'

theorem reach_lim (h : Target a γ) :
    Tendsto (fun t : ℕ => reach a γ t / (t:ℝ)^2) atTop (𝓝 (√2 * √(energy a γ))) := by
  have hx := (tendsto_const_nhds (x := gap γ)).div_atTop (pow_top (by decide : 2 ≠ 0))
  have hz := ((tendsto_const_nhds (x := √2)).add hx).mul (energy_lim h).sqrt
  rw [add_zero] at hz
  apply hz.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
  unfold reach threshold
  field_simp

theorem reach_repeats (h : Target a γ) :
    ∀ᶠ t : ℕ in atTop, reach a γ t ^ 4 ≤ 4 * (↑(t^64:ℕ):ℝ) := by
  have hz := ((reach_lim h).pow 4).mul (pow_ratio (by decide : 8 < 64))
  rw [mul_zero] at hz
  filter_upwards [hz.eventually_lt_const (show (0:ℝ) < 4 by norm_num),
    eventually_gt_atTop (0:ℕ)] with t hd ht
  rw [Nat.cast_pow]
  have he : (reach a γ t/(t:ℝ)^2)^4 * (t^8/(t:ℝ)^64) =
      reach a γ t ^ 4 / (t:ℝ)^64 := by field_simp
  rw [he, div_lt_iff₀ (by positivity)] at hd
  exact hd.le

theorem lower_rate (h : Target a γ) :
    Rate 4 (fun t => lowerHit (reach a γ t)) (-energy a γ) := by
  have hz := reach_lim h
  have h₁ := hz.mul (pow_ratio (by decide : 2 < 4))
  have h₂ := (tendsto_const_nhds (x := (2:ℝ))).div_atTop (pow_top (by decide : 4 ≠ 0))
  have hh := ((((hz.pow 2).div_const 2).neg).sub (h₁.const_mul 4)).sub h₂
  have he : 0 ≤ energy a γ := by linarith [h.energy]
  rw [mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2), sq_sqrt he,
    mul_zero, mul_zero, sub_zero, sub_zero] at hh
  rw [show (2:ℝ)* energy a γ / 2 = energy a γ by ring] at hh
  apply Rate.exp (by decide : 4 ≠ 0)
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
  field_simp

theorem success_rate (h : Target a γ) : Rate 4 (success a γ) (-energy a γ) := by
  have hr := (lower_rate h).div (Rate.const (by decide) (by norm_num : (0:ℝ) < 2))
  rw [sub_zero] at hr
  exact hr

theorem live_success (h : Target a γ) :
    ∀ᶠ t in atTop, success a γ t ≤ lowerHit (reach a γ t) - discarded t := by
  filter_upwards [discarded_small (success_rate h)] with t ht
  unfold success at *
  linarith

theorem draws_rate (h : Target a γ) :
    Rate 4 (fun t => (draws a γ t:ℝ)) (energy a γ) := by
  have hh := ((Rate.const (by decide) (by norm_num : (0:ℝ) < 8)).mul maps_rate).div
    (success_rate h)
  rw [zero_add, sub_neg_eq_add, zero_add] at hh
  exact hh.ceil (by linarith [h.energy])

theorem exp_rate (w : ℝ) :
    Rate 4 (fun t : ℕ => exp (-(w*(t:ℝ)^4))) (-w) := by
  apply Rate.exp (by decide)
  apply (tendsto_const_nhds (x := -w)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
  field_simp

theorem degree_rate (h : Target a γ) {w : ℝ} (hw : w ≤ energy a γ) :
    Rate 4 (fun t => (degree a γ w t:ℝ)) (energy a γ-w) := by
  have ht := ((Rate.const (by decide) (by norm_num : (0:ℝ) < 4)).mul (draws_rate h)).mul
    (exp_rate w)
  have he := ht.add ((Rate.const (by decide) (by norm_num : (0:ℝ) < 8)).mul maps_rate)
  rw [zero_add, zero_add, ← sub_eq_add_neg, max_eq_left (sub_nonneg.mpr hw)] at he
  exact he.ceil (sub_nonneg.mpr hw)

/-- Log rate of the factor for one size step, including the factor
allowing arbitrary interleavings. -/
theorem branch_rate (h : Target a γ) {w : ℝ} (hw : w ≤ energy a γ) :
    Rate 4 (fun t => ((↑(2*(1+maps t * degree a γ w t)+1:ℕ)):ℝ)) (energy a γ-w) := by
  have h₁ := Rate.const (by decide : 4 ≠ 0) zero_lt_one
  have h₂ := Rate.const (by decide : 4 ≠ 0) (by norm_num : (0:ℝ) < 2)
  have he := (h₂.mul (h₁.add (maps_rate.mul (degree_rate h hw)))).add h₁
  rw [zero_add, zero_add, max_eq_right (sub_nonneg.mpr hw),
    max_eq_left (sub_nonneg.mpr hw)] at he
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using he

theorem update_rate (h : Target a γ) :
    Rate 4 (fun t => (↑(2*(parameters a γ t).dataBranch+1:ℕ):ℝ)) (updateExp a γ) :=
  branch_rate h h.energy

theorem query_rate (h : Target a γ) :
    Rate 4 (fun t => (↑(2*(parameters a γ t).queryBranch+1:ℕ):ℝ)) (queryExp a γ) :=
  branch_rate h (energy_ge_sq h.denom γ)

end DetANN.Sizes
