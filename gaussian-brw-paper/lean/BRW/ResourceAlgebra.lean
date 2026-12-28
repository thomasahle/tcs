import BRW.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace GaussianBRW

/-! Deterministic exponent bookkeeping for the spherical resource bounds.

The probabilistic part of the spherical theorem supplies endpoint counts of the
form `N^(1-a^2)` and `N^(1-a^2-b^2)`.  This file proves the exact conversion
from those powers to the target `n`-exponents once `N = n^L`, with
`u = sqrt U` and `q = sqrt Q`.  No probability or asymptotic notation is used.
-/

/-- The data-coordinate balanced threshold has exponent exactly `u^2`. -/
theorem balanced_data_exponent
    (s u q : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (hu : 0 ≤ u) (hq : 0 ≤ q) (h : u + q > 0) :
    exponentL s u q * (1 - (balancedA s u q) ^ 2) = u ^ 2 := by
  have hD : 0 < discriminant s u q := discriminant_pos hs hs1 hu hq h
  have hDne : discriminant s u q ≠ 0 := ne_of_gt hD
  have hsqrtne : Real.sqrt (discriminant s u q) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hD)
  have hsquare : (Real.sqrt (discriminant s u q)) ^ 2 =
      discriminant s u q := Real.sq_sqrt (le_of_lt hD)
  have hden : 1 - s ^ 2 ≠ 0 := by nlinarith
  unfold exponentL balancedA
  field_simp [hDne, hsqrtne, hden]
  rw [hsquare]
  unfold discriminant
  ring

/-- The query-coordinate balanced threshold has exponent exactly `q^2`. -/
theorem balanced_query_exponent
    (s u q : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (hu : 0 ≤ u) (hq : 0 ≤ q) (h : u + q > 0) :
    exponentL s u q * (1 - (balancedB s u q) ^ 2) = q ^ 2 := by
  have hD : 0 < discriminant s u q := discriminant_pos hs hs1 hu hq h
  have hDne : discriminant s u q ≠ 0 := ne_of_gt hD
  have hsqrtne : Real.sqrt (discriminant s u q) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hD)
  have hsquare : (Real.sqrt (discriminant s u q)) ^ 2 =
      discriminant s u q := Real.sq_sqrt (le_of_lt hD)
  have hden : 1 - s ^ 2 ≠ 0 := by nlinarith
  unfold exponentL balancedB
  field_simp [hDne, hsqrtne, hden]
  rw [hsquare]
  unfold discriminant
  ring

/-- The joint endpoint exponent is `u^2 + q^2 - L`. -/
theorem balanced_joint_exponent
    (s u q : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (hu : 0 ≤ u) (hq : 0 ≤ q) (h : u + q > 0) :
    exponentL s u q *
        (1 - (balancedA s u q) ^ 2 - (balancedB s u q) ^ 2) =
      u ^ 2 + q ^ 2 - exponentL s u q := by
  have hdata := balanced_data_exponent s u q hs hs1 hu hq h
  have hquery := balanced_query_exponent s u q hs hs1 hu hq h
  linarith

/-- The far-candidate exponent is at most the query exponent under the
ALRW/far condition `L >= 1 + u^2`. -/
theorem far_candidate_exponent_le_query
    (s u q : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (hu : 0 ≤ u) (hq : 0 ≤ q) (h : u + q > 0)
    (hfar : exponentL s u q ≥ 1 + u ^ 2) :
    1 + exponentL s u q *
        (1 - (balancedA s u q) ^ 2 - (balancedB s u q) ^ 2) ≤ q ^ 2 := by
  have hjoint := balanced_joint_exponent s u q hs hs1 hu hq h
  linarith

/-- Exact conversion of the endpoint count to the target data-space exponent.
If `N = n^L`, then `N^(1-a^2) = n^(u^2)` at the level of exponents. -/
theorem data_incidence_exponent
    (s u q : ℝ) (hs : 0 < s) (hs1 : s < 1)
    (hu : 0 ≤ u) (hq : 0 ≤ q) (h : u + q > 0) :
    1 + exponentL s u q * (1 - (balancedA s u q) ^ 2) = 1 + u ^ 2 := by
  have hdata := balanced_data_exponent s u q hs hs1 hu hq h
  linarith

end GaussianBRW
