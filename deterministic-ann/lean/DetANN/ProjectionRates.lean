import DetANN.CapRates

/-!
The fourth-order tensor and all high-moment penalties fit within
one initial conditional-expectation budget. The estimates below use
the formal row bound, which grows cubically in the moment order.
-/
noncomputable section
open Real Filter Topology
namespace DetANN.Sizes

theorem poly_rate {p : ℕ} (hp : p ≠ 0) (k : ℕ) :
    Rate p (fun t => (t:ℝ)^k) 0 := by
  simpa only [mul_zero] using (Rate.id hp).pow k

theorem tol_lim : Tendsto tol atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (pow_top (by decide : 4 ≠ 0))

theorem tensor_small :
    ∀ᶠ t in atTop, ∀ D ≤ high t,
      tensorBound D (maps t) / (tol t ^ 2 / 1000)^2 ≤ 1/2 := by
  have hc : 0 < 8000000 * momentC := by unfold momentC; positivity
  have hr := ((Rate.const (by decide : 2 ≠ 0) hc).mul
    ((high_rate (by decide : 1 < 2)).pow 4)).mul (poly_rate (by decide) 16)
  have he := hr.lt maps_rate_two (by simp; linarith [log_two_strict])
  filter_upwards [he,eventually_gt_atTop (0:ℕ)] with t h₁ ht
  intro D hD
  have hd : (D:ℝ)^4 ≤ (high t:ℝ)^4 := by
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hD) _
  have hh := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hc.le)
    (by positivity : 0 ≤ (t:ℝ)^16)).trans h₁.le
  have hm : 0 < (maps t:ℝ) := by exact_mod_cast maps_pos t
  unfold tensorBound tol
  field_simp
  linarith

theorem variance_small :
    ∀ᶠ t in atTop, rowCost 1 / b t + tol t ^ 2 / 1000 ≤ tol t ^ 2 / 100 := by
  have hu := (tendsto_const_nhds (x := rowCost 1)).div_atTop (pow_top (by decide : 24 ≠ 0))
  filter_upwards [hu.eventually_lt_const (by norm_num : (0:ℝ)<9/1000),
    eventually_gt_atTop (0:ℕ)] with t hh ht
  rw [div_lt_iff₀ (by positivity)] at hh
  unfold b tol
  rw [Nat.cast_pow]
  field_simp
  linarith

theorem row_small :
    ∀ᶠ t in atTop, rowCost (h t) / b t / tol t ^ 2 ≤ 1/(2:ℝ)^24 := by
  have hu := (tendsto_const_nhds (x := 16 * momentC^3)).div_atTop
    (pow_top (by decide : 12 ≠ 0))
  filter_upwards [hu.eventually_lt_const (by positivity : (0:ℝ)<1/2^24),
    eventually_gt_atTop (0:ℕ)] with t hh ht
  apply le_trans _ hh.le
  apply le_of_eq
  unfold rowCost h b tol
  rw [Nat.cast_pow, Nat.cast_pow]
  field_simp
  ring

theorem rows_small :
    ∀ᶠ t in atTop, (maps t:ℝ)*(2*rowBudget (h t) (b t) (tol t)) / err t ≤ 1/4 := by
  filter_upwards [row_small,eventually_gt_atTop (0:ℕ)] with t hrow ht
  have ht' : 1 ≤ h t := by unfold h; exact Nat.one_le_pow _ _ ht
  have he : 0 < err t := by unfold err; positivity
  have h₀ : 0 ≤ rowCost (h t) / b t / tol t ^ 2 := by
    unfold rowCost momentC
    positivity
  have hm : (maps t:ℝ) ≤ (2:ℝ)^h t := by
    unfold maps h
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right ht (by decide))
  have hr : rowBudget (h t) (b t) (tol t) ≤ (1/(2:ℝ)^24)^h t :=
    pow_le_pow_left₀ h₀ hrow _
  calc
    _ ≤ (2:ℝ)^h t * (2*(1/(2:ℝ)^24)^h t) / err t :=
      div_le_div_of_nonneg_right (mul_le_mul hm
        (mul_le_mul_of_nonneg_left hr (by norm_num))
        (mul_nonneg (by norm_num) (pow_nonneg h₀ _)) (by positivity)) he.le
    _ = 2*(1/8:ℝ)^h t := by
      rw [err, pow_mul, div_div_eq_mul_div, div_one, mul_left_comm, ← mul_pow, mul_assoc, ← mul_pow]
      norm_num
    _ ≤ 2*(1/8:ℝ)^1 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) ht')
        (by norm_num)
    _ = _ := by norm_num

theorem projection_ok :
    ∀ᶠ t in atTop, ∀ D ≤ high t,
      ProjectionParams D (b t) (maps t) (h t) (tol t) (err t) := by
  filter_upwards [tensor_small,variance_small,rows_small,
    tol_lim.eventually_lt_const (by norm_num : (0:ℝ)<1/5),
    eventually_gt_atTop (0:ℕ)] with t ht hv hr hd hp
  intro D hD
  refine ⟨by unfold h; positivity, tol_pos hp,hd.le,by unfold err; positivity,hv,?_⟩
  unfold potentialBound
  linarith [ht D hD]

end DetANN.Sizes
