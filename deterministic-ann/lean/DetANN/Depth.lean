import DetANN.Overhead
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Comparison between the explicit tree counters and powers of n.
We charge even the full local complexity polynomial at every visit.
The radius depth has no dependence on the query and is common to all
dimensions in the selected range.
-/
noncomputable section
open Real Filter Topology
namespace DetANN.Sizes

theorem tol_le_one {t : ℕ} (ht : 0 < t) : tol t ≤ 1 := by
  unfold tol
  exact one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ (by exact_mod_cast ht)) |>.trans_eq (one_div_one)

theorem rad_depth_ok {D t : ℕ} (ht : 0 < t) (hd : D ≤ high t) :
    (D:ℝ) * radiusRatio (tol t) ^ radDepth t < 1 := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hp := radiusRatio_pos (tol_pos ht).le (tol_le_one ht)
  have he : (D:ℝ) ≤ (2:ℝ)^t := by exact_mod_cast hd
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right he (pow_pos hp (radDepth t)).le) ?_
  rw [← log_lt_log_iff (by positivity) zero_lt_one, log_one, log_mul (by positivity)
    (by positivity), log_pow, log_pow]
  have h1 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp)
    (Nat.cast_nonneg (α := ℝ) (radDepth t))
  have h2 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) ht'.le
  have h3 : (radDepth t:ℝ)*(radiusRatio (tol t)-1) < -(t:ℝ) := by
    unfold radDepth radiusRatio tol
    push_cast
    field_simp
    linarith
  linarith

theorem radius_mono {D t : ℕ} (hd : D ≤ high t) :
    Scale.radiusBranch (slots t) D 1 ≤ radSlots t := by
  unfold radSlots Scale.radiusBranch distCount
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _)

/-- Contains the root costs and all radius costs. One spare size
factor absorbs the rounding of the depth budget. -/
def overhead (a γ : ℝ) (g : ℕ → ℕ) (k t : ℕ) :=
  localSize a γ t ^ k * (h t+1) * (2*radSlots t+1)^radDepth t * (2*g t+1)

variable {a γ ρ : ℝ} {g : ℕ → ℕ}

theorem overhead_rate (ha : Target a γ) (k : ℕ)
    (hg : Rate 4 (fun t => (↑(2*g t+1:ℕ):ℝ)) ρ) :
    Rate 100 (fun t => (overhead a γ g k t : ℝ)) 0 := by
  have h₁ : Rate 100 (fun t => (↑(localSize a γ t ^ k:ℕ):ℝ)) 0 := by
    simpa only [Nat.cast_pow, mul_zero] using (local_rate ha).pow k
  have h₂ : Rate 100 (fun t => (↑(h t+1:ℕ):ℝ)) 0 := by
    simpa [h] using (poly_rate (by decide : 100 ≠ 0) 4).add (Rate.const (by decide) zero_lt_one)
  have hr := ((h₁.nat_mul h₂).nat_mul all_rad_rate).nat_mul (hg.promote (by decide : 4 < 100))
  simpa only [zero_add] using hr

theorem ratio_limit (hg : Rate 4 (fun t => (↑(2*g t+1:ℕ):ℝ)) ρ) :
    Tendsto (fun t => log (2*(g t:ℝ)+1) / -log (shrink t)) atTop (𝓝 ρ) := by
  have he := hg.limit.div shrink_rate.limit.neg (by norm_num)
  rw [neg_neg, div_one] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
  simp only [Pi.div_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, ← neg_div]
  exact div_div_div_cancel_right₀ (by positivity : (t:ℝ)^4 ≠ 0) _ _

theorem pieces (ha : Target a γ) (k : ℕ)
    (hg : Rate 4 (fun t => (↑(2*g t+1:ℕ):ℝ)) ρ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in atTop, log (overhead a γ g k t) / (t:ℝ)^100 +
      log (2*(g t:ℝ)+1) / -log (shrink t) < ρ + η := by
  have hh := (overhead_rate ha k hg).limit.add (ratio_limit hg)
  exact hh.eventually_lt_const (by linarith)

theorem allowance_le (a γ : ℝ) (g : ℕ → ℕ) (k t n D : ℕ)
    (hd : D ≤ high t) :
    localSize a γ t ^ k * allowance (h t) (Scale.radiusBranch (slots t) D 1)
      (g t) (depth n (shrink t)) (radDepth t) ≤
    overhead a γ g k t * (2*g t+1)^⌊log n / -log (shrink t)⌋₊ := by
  unfold allowance overhead depth
  apply le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (radius_mono hd)) 1) _))))
  rw [pow_succ']
  exact le_of_eq (by ring)

theorem power_bound {u n t G : ℕ} {r z : ℝ} (hu : 0 < u) (hn : 0 < n)
    (ht : 0 < t) (hG : 0 < G) (hr : 0 < r) (hr' : r < 1)
    (hsize : (t:ℝ)^100 ≤ log n)
    (hlog : log u / (t:ℝ)^100 + log G / -log r < z) :
    (↑(u * G^⌊log n / -log r⌋₊:ℕ):ℝ) ≤ (n:ℝ)^z := by
  have hnu : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hnG : (1:ℝ) ≤ G := by exact_mod_cast hG
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hl : 0 < log n := (by positivity : (0:ℝ) < (t:ℝ)^100).trans_le hsize
  have hmax := mul_le_mul_of_nonneg_right (Nat.floor_le
    (div_nonneg hl.le (neg_pos.mpr (log_neg hr hr')).le)) (log_nonneg hnG)
  have h₀ : log u ≤ (log u / (t:ℝ)^100) * log n := by
    apply (div_le_iff₀ hl).mp
    exact div_le_div_of_nonneg_left (log_nonneg hnu) (by positivity) hsize
  rw [Nat.cast_mul, Nat.cast_pow, ← log_le_log_iff (by positivity) (rpow_pos_of_pos hp _),
    log_rpow hp, log_mul (by positivity) (by positivity), log_pow]
  apply le_trans (add_le_add h₀ hmax)
  apply le_trans _ (mul_le_mul_of_nonneg_right hlog.le hl.le)
  exact le_of_eq (by ring)

theorem scaled_cost (ha : Target a γ) (k : ℕ)
    (hg : Rate 4 (fun t => (↑(2*g t+1:ℕ):ℝ)) ρ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, 0 < n → (t:ℝ)^100 ≤ log n → ∀ D ≤ high t,
      (↑(localSize a γ t ^ k * allowance (h t) (Scale.radiusBranch (slots t) D 1)
        (g t) (depth n (shrink t)) (radDepth t) : ℕ):ℝ) ≤ (n:ℝ)^(ρ+η) := by
  filter_upwards [pieces ha k hg hη, (overhead_rate ha k hg).pos,
    eventually_gt_atTop (0:ℕ)] with t hh hu ht
  intro n hn hsize D hd
  apply (Nat.cast_le.mpr (allowance_le a γ g k t n D hd)).trans
  apply power_bound (by exact_mod_cast hu) hn ht (by omega) (shrink_pos t)
    (shrink_lt ht) hsize
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using hh

end DetANN.Sizes
