import Mathlib.Probability.Martingale.OptionalStopping

namespace GaussianBRW

open MeasureTheory
open scoped ENNReal NNReal

/-! A direct project-facing wrapper for Mathlib's weak-L¹ Doob inequality.
The Gaussian tube proof uses this statement for the squared norm of a centered
walk. The construction of that filtration and submartingale is a separate
modeling layer. -/

theorem weak_L1_doob
    {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {𝒢 : Filtration ℕ ‹MeasurableSpace Ω›}
    {f : ℕ → Ω → ℝ}
    (hsub : Submartingale f 𝒢 μ) (hnonneg : ∀ n ω, 0 ≤ f n ω)
    (ε : ℝ≥0) (n : ℕ) :
    ε * μ {ω | (ε : ℝ) ≤
      (Finset.range (n + 1)).sup' (Finset.nonempty_range_add_one)
        (fun k => f k ω)} ≤
      ENNReal.ofReal
        (∫ ω in {ω | (ε : ℝ) ≤
          (Finset.range (n + 1)).sup' (Finset.nonempty_range_add_one)
            (fun k => f k ω)}, f n ω ∂μ) := by
  have hnonneg' : 0 ≤ f := by
    intro j ω
    exact hnonneg j ω
  exact MeasureTheory.maximal_ineq hsub hnonneg' n

end GaussianBRW
