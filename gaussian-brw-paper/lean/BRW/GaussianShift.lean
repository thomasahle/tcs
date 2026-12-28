import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace GaussianBRW
open ProbabilityTheory
open scoped NNReal

/-- The pointwise likelihood ratio for translating a nondegenerate scalar
Gaussian. This is the one-coordinate change-of-measure identity used in the
text's tilted-walk calculation. -/
theorem gaussian_pdf_shift_ratio (μ t : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (x : ℝ) :
    gaussianPDFReal (μ + t) v x =
      Real.exp (t * (x - μ) / (v : ℝ) - t ^ 2 / (2 * (v : ℝ))) *
        gaussianPDFReal μ v x := by
  rw [gaussianPDFReal]
  have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hexp : -((x - (μ + t)) ^ 2) / (2 * (v : ℝ)) =
      (t * (x - μ) / (v : ℝ) - t ^ 2 / (2 * (v : ℝ))) +
        (-((x - μ) ^ 2) / (2 * (v : ℝ))) := by
    field_simp [hvR]
    ring
  calc
    (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp (-((x - (μ + t)) ^ 2) / (2 * (v : ℝ))) =
        (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
          Real.exp ((t * (x - μ) / (v : ℝ) - t ^ 2 / (2 * (v : ℝ))) +
            (-((x - μ) ^ 2) / (2 * (v : ℝ)))) := by
      rw [hexp]
    _ = Real.exp (t * (x - μ) / (v : ℝ) - t ^ 2 / (2 * (v : ℝ))) *
        ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
          Real.exp (-((x - μ) ^ 2) / (2 * (v : ℝ)))) := by
      rw [Real.exp_add]
      ring

/-- The same identity with the centered increment written explicitly. -/
theorem gaussian_pdf_centered_shift_ratio (μ t : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (y : ℝ) :
    gaussianPDFReal (μ + t) v (μ + y) =
      Real.exp (t * y / (v : ℝ) - t ^ 2 / (2 * (v : ℝ))) *
        gaussianPDFReal μ v (μ + y) := by
  simpa using gaussian_pdf_shift_ratio μ t v hv (μ + y)

end GaussianBRW
