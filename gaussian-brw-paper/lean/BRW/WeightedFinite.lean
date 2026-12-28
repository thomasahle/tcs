import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

namespace GaussianBRW

open BigOperators
open scoped BigOperators

/-! Finite weighted-event bookkeeping.  These lemmas are the exact summation
step used after a pointwise likelihood-ratio estimate.  They do not assume a
probability measure or a path-space construction. -/

def finiteWeightedSum {Ω : Type*} [Fintype Ω]
    (event : Ω → Prop) (f : Ω → ℝ) [DecidablePred event] : ℝ :=
  ∑ ω ∈ (Finset.univ.filter event), f ω

theorem finiteWeighted_event_lower
    {Ω : Type*} [Fintype Ω] (event : Ω → Prop) [DecidablePred event]
    (p q : Ω → ℝ) (c : ℝ)
    (hpoint : ∀ ω, event ω → c * p ω ≤ q ω) :
    c * finiteWeightedSum event p ≤ finiteWeightedSum event q := by
  classical
  unfold finiteWeightedSum
  calc
    c * (∑ ω ∈ (Finset.univ.filter event), p ω) =
        ∑ ω ∈ (Finset.univ.filter event), c * p ω := by
          rw [Finset.mul_sum]
    _ ≤ ∑ ω ∈ (Finset.univ.filter event), q ω := by
      apply Finset.sum_le_sum
      intro ω hω
      exact hpoint ω (Finset.mem_filter.mp hω).2

theorem finiteWeighted_event_upper
    {Ω : Type*} [Fintype Ω] (event : Ω → Prop) [DecidablePred event]
    (p q : Ω → ℝ) (c : ℝ)
    (hpoint : ∀ ω, event ω → q ω ≤ c * p ω) :
    finiteWeightedSum event q ≤ c * finiteWeightedSum event p := by
  classical
  unfold finiteWeightedSum
  calc
    (∑ ω ∈ (Finset.univ.filter event), q ω) ≤
        ∑ ω ∈ (Finset.univ.filter event), c * p ω := by
      apply Finset.sum_le_sum
      intro ω hω
      exact hpoint ω (Finset.mem_filter.mp hω).2
    _ = c * (∑ ω ∈ (Finset.univ.filter event), p ω) := by
      rw [Finset.mul_sum]

end GaussianBRW
