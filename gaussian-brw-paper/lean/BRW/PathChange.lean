import BRW.GaussianShift
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace GaussianBRW

open ProbabilityTheory
open scoped BigOperators NNReal

/-- Finite-dimensional change of measure for a translated scalar Gaussian path.

This is the exact density identity obtained by multiplying the one-step
translation likelihood ratios over a path of length `m`.  It is stated at the
finite-dimensional density level, so no path-space measure or filtration is
implicit in the theorem. -/
theorem gaussian_path_pdf_shift_ratio
    (m : ℕ) (μ t : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (y : Fin m → ℝ) :
    (∏ i : Fin m, gaussianPDFReal (μ + t) v (μ + y i)) =
      Real.exp (∑ i : Fin m,
        (t * y i / (v : ℝ) - t ^ 2 / (2 * (v : ℝ)))) *
        (∏ i : Fin m, gaussianPDFReal μ v (μ + y i)) := by
  classical
  calc
    (∏ i : Fin m, gaussianPDFReal (μ + t) v (μ + y i)) =
        ∏ i : Fin m,
          (Real.exp (t * y i / (v : ℝ) - t ^ 2 / (2 * (v : ℝ))) *
            gaussianPDFReal μ v (μ + y i)) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact gaussian_pdf_centered_shift_ratio μ t v hv (y i)
    _ = (∏ i : Fin m,
          Real.exp (t * y i / (v : ℝ) - t ^ 2 / (2 * (v : ℝ)))) *
          (∏ i : Fin m, gaussianPDFReal μ v (μ + y i)) := by
      rw [Finset.prod_mul_distrib]
    _ = Real.exp (∑ i : Fin m,
          (t * y i / (v : ℝ) - t ^ 2 / (2 * (v : ℝ)))) *
          (∏ i : Fin m, gaussianPDFReal μ v (μ + y i)) := by
      rw [← Real.exp_sum]

/-- The path likelihood exponent can be collected into the endpoint sum and
path length. -/
theorem gaussian_path_pdf_shift_ratio_sum
    (m : ℕ) (μ t : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (y : Fin m → ℝ) :
    (∏ i : Fin m, gaussianPDFReal (μ + t) v (μ + y i)) =
      Real.exp
        (t * (∑ i : Fin m, y i) / (v : ℝ) -
          (m : ℝ) * t ^ 2 / (2 * (v : ℝ))) *
        (∏ i : Fin m, gaussianPDFReal μ v (μ + y i)) := by
  rw [gaussian_path_pdf_shift_ratio m μ t v hv y]
  congr 1
  have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have h₁ : (∑ i : Fin m, t * y i / (v : ℝ)) =
      t * (∑ i : Fin m, y i) / (v : ℝ) := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    rw [← Finset.mul_sum]
  have h₂ : (∑ _i : Fin m, t ^ 2 / (2 * (v : ℝ))) =
      (m : ℝ) * t ^ 2 / (2 * (v : ℝ)) := by
    simp [Finset.sum_const, nsmul_eq_mul] <;> field_simp [hvR] <;> ring
  rw [Finset.sum_sub_distrib, h₁, h₂]

end GaussianBRW
