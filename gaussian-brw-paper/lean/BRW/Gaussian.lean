import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace GaussianBRW
open MeasureTheory
open ProbabilityTheory
open scoped ENNReal NNReal

/-- A scalar Gaussian Chernoff bound, stated directly for the Gaussian measure.
The proof is an application of the integral Markov inequality and the exact
Gaussian MGF from Mathlib. -/
theorem gaussian_tail_chernoff (μ : ℝ) (v : ℝ≥0) (t r : ℝ) (ht : 0 ≤ t) :
    gaussianReal μ v {x : ℝ | r ≤ x} ≤
      ENNReal.ofReal (Real.exp (-t * r + (μ : ℝ) * t + (v : ℝ) * t ^ 2 / 2)) := by
  let f : ℝ → ℝ := fun x ↦ Real.exp (t * x - t * r)
  have hf0 : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (gaussianReal μ v) :=
    integrable_exp_mul_gaussianReal (μ := μ) (v := v) t
  have hf : Integrable f (gaussianReal μ v) := by
    have hrewrite : f = (fun x : ℝ ↦ Real.exp (-t * r) * Real.exp (t * x)) := by
      funext x
      dsimp [f]
      rw [← Real.exp_add]
      ring_nf
    rw [hrewrite]
    exact hf0.const_mul _
  have hnonneg : 0 ≤ᵐ[gaussianReal μ v] f := ae_of_all _ (fun x ↦ (Real.exp_pos _).le)
  have hmajor : ∀ x ∈ ({x : ℝ | r ≤ x} : Set ℝ), 1 ≤ f x := by
    intro x hx
    dsimp [f]
    apply Real.one_le_exp
    simpa [mul_sub] using mul_nonneg ht (sub_nonneg.mpr hx)
  have hmark := hf.measure_le_integral hnonneg hmajor
  have hint : (∫ x, f x ∂gaussianReal μ v) =
      Real.exp (-t * r + μ * t + (v : ℝ) * t ^ 2 / 2) := by
    have hrewrite : f = (fun x : ℝ ↦ Real.exp (-t * r) * Real.exp (t * x)) := by
      funext x
      dsimp [f]
      rw [← Real.exp_add]
      ring_nf
    rw [hrewrite, integral_const_mul]
    change Real.exp (-t * r) * mgf (fun x : ℝ ↦ x) (gaussianReal μ v) t = _
    rw [mgf_fun_id_gaussianReal]
    rw [← Real.exp_add]
    ring_nf
  rw [hint] at hmark
  exact hmark

end GaussianBRW
