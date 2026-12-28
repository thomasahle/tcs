import BRW.PathChange
import BRW.TubeElementary
import BRW.WeightedFinite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace GaussianBRW

open scoped NNReal

open ProbabilityTheory
open scoped BigOperators NNReal

/-! Finite weighted substitutes for the centered Gaussian tube estimate.

The analytic tube theorem in the paper integrates over a path-space event.  The
following definitions and lemmas isolate the exact finite-dimensional statement
that is needed after discretising the path space: a pointwise likelihood-ratio
bound on every path in an event can be summed over any finite set of paths.
There is no probability-space or path-space construction hidden here.
-/

noncomputable def pairPathBaseWeight
    (m : ℕ) (μ₁ μ₂ : ℝ) (v₁ v₂ : ℝ≥0)
    (y : Fin m → ℝ × ℝ) : ℝ :=
  (∏ i : Fin m, gaussianPDFReal μ₁ v₁ (μ₁ + (y i).1)) *
    (∏ i : Fin m, gaussianPDFReal μ₂ v₂ (μ₂ + (y i).2))

noncomputable def pairPathShiftWeight
    (m : ℕ) (μ₁ μ₂ t₁ t₂ : ℝ) (v₁ v₂ : ℝ≥0)
    (y : Fin m → ℝ × ℝ) : ℝ :=
  ∏ i : Fin m,
    gaussianPDFReal (μ₁ + t₁) v₁ (μ₁ + (y i).1) *
      gaussianPDFReal (μ₂ + t₂) v₂ (μ₂ + (y i).2)

/-- Summing the pointwise two-coordinate likelihood lower bound over a finite
path event.  The hypotheses `hsum₁` and `hsum₂` are the endpoint bounds that a
separate deterministic tube lemma supplies for paths in the event. -/
theorem finite_pair_tube_shift_lower
    {Ω : Type*} [Fintype Ω]
    (m : ℕ) (μ₁ μ₂ t₁ t₂ : ℝ) (v₁ v₂ : ℝ≥0)
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (w₁ w₂ : ℝ)
    (Y : Ω → Fin m → ℝ × ℝ)
    (event : Ω → Prop) [DecidablePred event]
    (hEvent : ∀ ω, event ω →
      |∑ i : Fin m, (Y ω i).1| ≤ w₁ ∧
      |∑ i : Fin m, (Y ω i).2| ≤ w₂) :
    Real.exp
        (-((m : ℝ) * t₁ ^ 2 / (2 * (v₁ : ℝ))) -
            |t₁| * w₁ / (v₁ : ℝ) +
         (-((m : ℝ) * t₂ ^ 2 / (2 * (v₂ : ℝ))) -
            |t₂| * w₂ / (v₂ : ℝ))) *
      finiteWeightedSum event (fun ω ↦ pairPathBaseWeight m μ₁ μ₂ v₁ v₂ (Y ω)) ≤
      finiteWeightedSum event (fun ω ↦ pairPathShiftWeight m μ₁ μ₂ t₁ t₂ v₁ v₂ (Y ω)) := by
  apply finiteWeighted_event_lower
  intro ω hω
  rcases hEvent ω hω with ⟨h₁, h₂⟩
  simpa [pairPathBaseWeight, pairPathShiftWeight] using
    (gaussian_pair_path_pdf_shift_ratio_lower_of_sum_bounds
      m μ₁ μ₂ t₁ t₂ v₁ v₂ hv₁ hv₂ w₁ w₂ (Y ω) h₁ h₂)

/-- The matching finite weighted upper bound. -/
theorem finite_pair_tube_shift_upper
    {Ω : Type*} [Fintype Ω]
    (m : ℕ) (μ₁ μ₂ t₁ t₂ : ℝ) (v₁ v₂ : ℝ≥0)
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (w₁ w₂ : ℝ)
    (Y : Ω → Fin m → ℝ × ℝ)
    (event : Ω → Prop) [DecidablePred event]
    (hEvent : ∀ ω, event ω →
      |∑ i : Fin m, (Y ω i).1| ≤ w₁ ∧
      |∑ i : Fin m, (Y ω i).2| ≤ w₂) :
      finiteWeightedSum event (fun ω ↦ pairPathShiftWeight m μ₁ μ₂ t₁ t₂ v₁ v₂ (Y ω)) ≤
    Real.exp
        (-((m : ℝ) * t₁ ^ 2 / (2 * (v₁ : ℝ))) +
            |t₁| * w₁ / (v₁ : ℝ) +
         (-((m : ℝ) * t₂ ^ 2 / (2 * (v₂ : ℝ))) +
            |t₂| * w₂ / (v₂ : ℝ))) *
      finiteWeightedSum event (fun ω ↦ pairPathBaseWeight m μ₁ μ₂ v₁ v₂ (Y ω)) := by
  apply finiteWeighted_event_upper
  intro ω hω
  rcases hEvent ω hω with ⟨h₁, h₂⟩
  simpa [pairPathBaseWeight, pairPathShiftWeight] using
    (gaussian_pair_path_pdf_shift_ratio_upper_of_sum_bounds
      m μ₁ μ₂ t₁ t₂ v₁ v₂ hv₁ hv₂ w₁ w₂ (Y ω) h₁ h₂)

end GaussianBRW

namespace GaussianBRW

open scoped NNReal

/-- The lower finite weighted tube bound with the event expressed directly as
all prefix sums of the increment path remaining in a rectangular tube. -/
theorem finite_pair_tube_shift_lower_of_box_tube
    {Ω : Type*} [Fintype Ω]
    (m : ℕ) (μ₁ μ₂ t₁ t₂ : ℝ) (v₁ v₂ : ℝ≥0)
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (w₁ w₂ : ℝ)
    (Y : Ω → Fin m → ℝ × ℝ)
    (event : Ω → Prop) [DecidablePred event]
    (hEvent : ∀ ω, event ω →
      boxTubePath (List.ofFn (Y ω)) w₁ w₂) :
    Real.exp
        (-((m : ℝ) * t₁ ^ 2 / (2 * (v₁ : ℝ))) -
            |t₁| * w₁ / (v₁ : ℝ) +
         (-((m : ℝ) * t₂ ^ 2 / (2 * (v₂ : ℝ))) -
            |t₂| * w₂ / (v₂ : ℝ))) *
      finiteWeightedSum event (fun ω ↦ pairPathBaseWeight m μ₁ μ₂ v₁ v₂ (Y ω)) ≤
      finiteWeightedSum event (fun ω ↦ pairPathShiftWeight m μ₁ μ₂ t₁ t₂ v₁ v₂ (Y ω)) := by
  apply finite_pair_tube_shift_lower m μ₁ μ₂ t₁ t₂ v₁ v₂ hv₁ hv₂ w₁ w₂ Y event
  intro ω hω
  have hEndpoint := boxTubePath_endpoint_sum (hEvent ω hω)
  simpa [List.sum_ofFn, Prod.fst_sum, Prod.snd_sum] using hEndpoint

/-- The matching upper finite weighted tube bound for a rectangular prefix tube. -/
theorem finite_pair_tube_shift_upper_of_box_tube
    {Ω : Type*} [Fintype Ω]
    (m : ℕ) (μ₁ μ₂ t₁ t₂ : ℝ) (v₁ v₂ : ℝ≥0)
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (w₁ w₂ : ℝ)
    (Y : Ω → Fin m → ℝ × ℝ)
    (event : Ω → Prop) [DecidablePred event]
    (hEvent : ∀ ω, event ω →
      boxTubePath (List.ofFn (Y ω)) w₁ w₂) :
      finiteWeightedSum event (fun ω ↦ pairPathShiftWeight m μ₁ μ₂ t₁ t₂ v₁ v₂ (Y ω)) ≤
    Real.exp
        (-((m : ℝ) * t₁ ^ 2 / (2 * (v₁ : ℝ))) +
            |t₁| * w₁ / (v₁ : ℝ) +
         (-((m : ℝ) * t₂ ^ 2 / (2 * (v₂ : ℝ))) +
            |t₂| * w₂ / (v₂ : ℝ))) *
      finiteWeightedSum event (fun ω ↦ pairPathBaseWeight m μ₁ μ₂ v₁ v₂ (Y ω)) := by
  apply finite_pair_tube_shift_upper m μ₁ μ₂ t₁ t₂ v₁ v₂ hv₁ hv₂ w₁ w₂ Y event
  intro ω hω
  have hEndpoint := boxTubePath_endpoint_sum (hEvent ω hω)
  simpa [List.sum_ofFn, Prod.fst_sum, Prod.snd_sum] using hEndpoint

end GaussianBRW
