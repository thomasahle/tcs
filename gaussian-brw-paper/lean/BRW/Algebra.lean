import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace GaussianBRW

/-! The exact exponent algebra from Sections 2 and 3 of the paper. -/

noncomputable def rate (s a b : ℝ) : ℝ := (a ^ 2 - 2 * s * a * b + b ^ 2) / (1 - s ^ 2)

def discriminant (s u q : ℝ) : ℝ := u ^ 2 + q ^ 2 + 2 * s * u * q

noncomputable def balancedA (s u q : ℝ) : ℝ :=
  (q + s * u) / Real.sqrt (discriminant s u q)

noncomputable def balancedB (s u q : ℝ) : ℝ :=
  (u + s * q) / Real.sqrt (discriminant s u q)

theorem discriminant_pos {s u q : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hu : 0 ≤ u) (hq : 0 ≤ q) (h : u + q > 0) :
    0 < discriminant s u q := by
  unfold discriminant
  have hs0 : 0 ≤ s := le_of_lt hs
  nlinarith [sq_nonneg (u - q), sq_nonneg (u + q)]

theorem near_rate (s u q : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (hu : 0 ≤ u) (hq : 0 ≤ q) (h : u + q > 0) :
    rate s (balancedA s u q) (balancedB s u q) = 1 := by
  let D : ℝ := discriminant s u q
  have hD : 0 < D := by
    exact discriminant_pos hs hs1 hu hq h
  have hsquare : (Real.sqrt D) ^ 2 = D := by
    exact Real.sq_sqrt (le_of_lt hD)
  have hden : 1 - s ^ 2 ≠ 0 := by nlinarith
  have hDne : D ≠ 0 := ne_of_gt hD
  have hsqrtne : Real.sqrt D ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hD)
  unfold rate balancedA balancedB
  dsimp [D] at hsquare hDne ⊢
  dsimp [D] at hsqrtne
  field_simp [hden, hDne, hsqrtne]
  rw [hsquare]
  dsimp [discriminant]
  ring_nf

noncomputable def exponentL (s u q : ℝ) : ℝ := discriminant s u q / (1 - s ^ 2)

theorem far_gap (s u q : ℝ) (hs : s ^ 2 ≠ 1) :
    exponentL s u q - (1 + u ^ 2) =
      ((q + s * u) ^ 2 - (1 - s ^ 2)) / (1 - s ^ 2) := by
  unfold exponentL discriminant
  have hden : 1 - s ^ 2 ≠ 0 := by
    intro hden
    apply hs
    nlinarith
  field_simp [hden]
  ring_nf

theorem far_condition_iff
    (s u q : ℝ) (hs : 0 ≤ s) (hs1 : s < 1)
    (hu : 0 ≤ u) (hq : 0 ≤ q) :
    exponentL s u q ≥ 1 + u ^ 2 ↔
      Real.sqrt (1 - s ^ 2) ≤ q + s * u := by
  have hden : 0 < 1 - s ^ 2 := by nlinarith
  have hsq : (Real.sqrt (1 - s ^ 2)) ^ 2 = 1 - s ^ 2 :=
    Real.sq_sqrt (le_of_lt hden)
  have hsqrt : 0 ≤ Real.sqrt (1 - s ^ 2) := Real.sqrt_nonneg _
  have hsum : 0 ≤ q + s * u := by positivity
  constructor
  · intro hL
    have h : 0 ≤ exponentL s u q - (1 + u ^ 2) := sub_nonneg.mpr hL
    rw [far_gap s u q (by nlinarith [hden])] at h
    have hsq' : 1 - s ^ 2 ≤ (q + s * u) ^ 2 := by
      have hnum : 0 ≤ (q + s * u) ^ 2 - (1 - s ^ 2) := by
        simpa using (le_div_iff₀ hden).mp h
      linarith
    nlinarith
  · intro hsqrt_le
    have hsq' : 1 - s ^ 2 ≤ (q + s * u) ^ 2 := by
      nlinarith [hsq]
    have hnum : 0 ≤ (q + s * u) ^ 2 - (1 - s ^ 2) := by linarith
    have h : 0 ≤ exponentL s u q - (1 + u ^ 2) := by
      rw [far_gap s u q (by nlinarith [hden])]
      simpa using (le_div_iff₀ hden).mpr (by simpa using hnum)
    exact sub_nonneg.mp h

theorem alrw_correlation_conversion {c : ℝ} (hc : 1 < c) :
    c ^ 2 * Real.sqrt (1 - (1 - 1 / c ^ 2) ^ 2) =
      Real.sqrt (2 * c ^ 2 - 1) := by
  have hc0 : 0 < c := lt_trans (by norm_num) hc
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc0
  have hc2ne : c ^ 2 ≠ 0 := ne_of_gt hc2
  have hident : 1 - (1 - 1 / c ^ 2) ^ 2 =
      (2 * c ^ 2 - 1) / (c ^ 2) ^ 2 := by
    field_simp [hc2ne]
    ring
  have hright : 0 ≤ 2 * c ^ 2 - 1 := by nlinarith
  have hleft : 0 ≤ 1 - (1 - 1 / c ^ 2) ^ 2 := by
    rw [hident]
    positivity
  have hsleft : (Real.sqrt (1 - (1 - 1 / c ^ 2) ^ 2)) ^ 2 =
      1 - (1 - 1 / c ^ 2) ^ 2 := Real.sq_sqrt hleft
  have hsright : (Real.sqrt (2 * c ^ 2 - 1)) ^ 2 =
      2 * c ^ 2 - 1 := Real.sq_sqrt hright
  have hsq : (c ^ 2 * Real.sqrt (1 - (1 - 1 / c ^ 2) ^ 2)) ^ 2 =
      2 * c ^ 2 - 1 := by
    rw [mul_pow, hsleft, hident]
    field_simp [hc2ne]
  have hnonneg : 0 ≤ c ^ 2 * Real.sqrt (1 - (1 - 1 / c ^ 2) ^ 2) := by
    positivity
  have hrightnonneg : 0 ≤ Real.sqrt (2 * c ^ 2 - 1) := Real.sqrt_nonneg _
  nlinarith

theorem nonpos_corr_quadratic_bound {s x y : ℝ}
    (hs : s ≤ 0) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x ^ 2 + 2 * s * x * y + y ^ 2) / 2 ≤ (x ^ 2 + y ^ 2) / 2 := by
  have hsneg : 0 ≤ -s := neg_nonneg.mpr hs
  nlinarith [mul_nonneg (mul_nonneg hsneg hx) hy]

theorem balanced_multiplier_nonneg (s u q : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (hu : 0 ≤ u) (hq : 0 ≤ q) (h : u + q > 0) :
    0 ≤ balancedB s u q - s * balancedA s u q ∧
    0 ≤ balancedA s u q - s * balancedB s u q := by
  have hD : 0 < discriminant s u q := discriminant_pos hs hs1 hu hq h
  have hs0 : 0 ≤ s := hs.le
  have hqsu : 0 ≤ q + s * u := by positivity
  have husq : 0 ≤ u + s * q := by positivity
  have hsqrt : 0 < Real.sqrt (discriminant s u q) := Real.sqrt_pos.2 hD
  constructor
  · unfold balancedA balancedB
    field_simp
    have hfactor : u + s * q - s * (q + u * s) = u * (1 - s ^ 2) := by ring
    rw [hfactor]
    simp only [zero_mul]
    exact mul_nonneg hu (by nlinarith [hs, hs1])
  · unfold balancedA balancedB
    field_simp
    have hfactor : q + s * u - s * (u + q * s) = q * (1 - s ^ 2) := by ring
    rw [hfactor]
    simp only [zero_mul]
    exact mul_nonneg hq (by nlinarith [hs, hs1])

/-! The two endpoint inequalities used in the spherical proof can be made
explicit in the square-root parameterization.  Writing `u = √U` and
`q = √Q`, these identities are the algebraic reason that the exponential
Markov multipliers have nonnegative coordinates. -/
theorem balanced_endpoint_differences (s u q : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (hu : 0 ≤ u) (hq : 0 ≤ q) (h : u + q > 0) :
    balancedB s u q ^ 2 - s ^ 2 * balancedA s u q ^ 2 =
      (1 - s ^ 2) * ((1 + s ^ 2) * u ^ 2 + 2 * s * u * q) /
        (discriminant s u q) ∧
    balancedA s u q ^ 2 - s ^ 2 * balancedB s u q ^ 2 =
      (1 - s ^ 2) * ((1 + s ^ 2) * q ^ 2 + 2 * s * u * q) /
        (discriminant s u q) := by
  have hD : 0 < discriminant s u q := discriminant_pos hs hs1 hu hq h
  have hDne : discriminant s u q ≠ 0 := ne_of_gt hD
  have hsqrtne : Real.sqrt (discriminant s u q) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hD)
  have hsquare : (Real.sqrt (discriminant s u q)) ^ 2 =
      discriminant s u q := Real.sq_sqrt (le_of_lt hD)
  constructor
  · unfold balancedA balancedB
    field_simp [hDne, hsqrtne]
    rw [hsquare]
    unfold discriminant
    ring
  · unfold balancedA balancedB
    field_simp [hDne, hsqrtne]
    rw [hsquare]
    unfold discriminant
    ring

end GaussianBRW
