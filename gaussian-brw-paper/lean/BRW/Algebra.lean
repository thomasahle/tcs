import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

namespace GaussianBRW

/-! The exact exponent algebra from Sections 2 and 3 of the paper. -/

def rate (s a b : ℝ) : ℝ := (a ^ 2 - 2 * s * a * b + b ^ 2) / (1 - s ^ 2)

def discriminant (s u q : ℝ) : ℝ := u ^ 2 + q ^ 2 + 2 * s * u * q

def balancedA (s u q : ℝ) : ℝ :=
  (q + s * u) / Real.sqrt (discriminant s u q)

def balancedB (s u q : ℝ) : ℝ :=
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
  unfold rate balancedA balancedB
  dsimp [D] at hsquare hDne ⊢
  field_simp [hden, hDne, hsquare]
  ring

def exponentL (s u q : ℝ) : ℝ := discriminant s u q / (1 - s ^ 2)

theorem far_gap (s u q : ℝ) (hs : s ^ 2 ≠ 1) :
    exponentL s u q - (1 + u ^ 2) =
      ((q + s * u) ^ 2 - (1 - s ^ 2)) / (1 - s ^ 2) := by
  unfold exponentL discriminant
  field_simp [hs]
  ring

theorem nonpos_corr_quadratic_bound {s x y : ℝ}
    (hs : s ≤ 0) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x ^ 2 + 2 * s * x * y + y ^ 2) / 2 ≤ (x ^ 2 + y ^ 2) / 2 := by
  nlinarith [mul_nonneg (mul_nonneg (-s) hx) hy]

theorem balanced_multiplier_nonneg (s u q : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (hu : 0 ≤ u) (hq : 0 ≤ q) (h : u + q > 0) :
    0 ≤ balancedB s u q - s * balancedA s u q ∧
    0 ≤ balancedA s u q - s * balancedB s u q := by
  have hD : 0 < discriminant s u q := discriminant_pos hs hs1 hu hq h
  have hs0 : 0 ≤ s := hs.le
  have hqsu : 0 ≤ q + s * u := by positivity
  have husq : 0 ≤ u + s * q := by positivity
  have hsqrt : 0 < Real.sqrt (discriminant s u q) := Real.sqrt_pos.2 hD
  constructor <;>
    unfold balancedA balancedB
    field_simp
    · positivity
    · positivity

end GaussianBRW
