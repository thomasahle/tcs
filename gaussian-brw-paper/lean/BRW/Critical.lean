import BRW.LCA
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace GaussianBRW

open BigOperators
open scoped BigOperators

/-!
The analytic tube estimate in the paper supplies the two moment bounds for the
number of surviving leaves.  This file records the complete remaining
probability calculation.  In particular, no probabilistic step is hidden in a
phrase such as ``the second moment argument''.
-/

theorem critical_depth_weight_sum (B k : ℕ) :
    (Finset.sum (Finset.range (k + 1)) (fun i ↦
      (B : ℝ) ^ (2 * k - i) * (B : ℝ) ^ i)) =
      (k + 1 : ℝ) * (B : ℝ) ^ (2 * k) := by
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (B : ℝ) ^ (2 * k - i) * (B : ℝ) ^ i = (B : ℝ) ^ (2 * k) := by
    intro i hi
    have hik : i ≤ k := by
      exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [← pow_add]
    congr 1
    omega
  calc
    (Finset.sum (Finset.range (k + 1)) (fun i ↦
        (B : ℝ) ^ (2 * k - i) * (B : ℝ) ^ i)) =
        Finset.sum (Finset.range (k + 1)) (fun _i ↦ (B : ℝ) ^ (2 * k)) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hterm i hi
    _ = (k + 1 : ℝ) * (B : ℝ) ^ (2 * k) := by
      simp

theorem critical_survival_from_moments
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (X : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω)
    (hΩ : Fintype.card Ω ≠ 0)
    (k : ℕ) (h : ℝ)
    (hmean : Real.exp (-h) ≤ finiteAverage X)
    (hsecond : finiteAverage (fun ω ↦ X ω ^ 2) ≤
      (k + 1 : ℝ) * Real.exp (5 * h)) :
    finiteProbability (fun ω ↦ X ω > 0) ≥
      (Real.exp (-h)) ^ 2 / ((k + 1 : ℝ) * Real.exp (5 * h)) := by
  have hμpos : 0 < Real.exp (-h) := Real.exp_pos _
  have hmeanpos : 0 < finiteAverage X := lt_of_lt_of_le hμpos hmean
  have hsecondpos : 0 < finiteAverage (fun ω ↦ X ω ^ 2) := by
    by_contra hn
    have hz : finiteAverage (fun ω ↦ X ω ^ 2) = 0 :=
      le_antisymm (le_of_not_gt hn) (by
        unfold finiteAverage
        positivity)
    have hzero : ∀ ω, X ω = 0 := by
      intro ω
      have hnonneg : 0 ≤ X ω ^ 2 := sq_nonneg _
      have hle : X ω ^ 2 ≤ ∑ ω', X ω' ^ 2 := by
        exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ω)
      have hsumzero : (∑ ω', X ω' ^ 2) = 0 := by
        unfold finiteAverage at hz
        have hcardpos : 0 < (Fintype.card Ω : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero hΩ
        have hinvpos : 0 < (Fintype.card Ω : ℝ)⁻¹ := by positivity
        nlinarith [hz]
      have htermzero : X ω ^ 2 = 0 := le_antisymm (by simpa [hsumzero] using hle) hnonneg
      nlinarith [htermzero]
    have : finiteAverage X = 0 := by
      unfold finiteAverage
      simp [hzero]
    linarith
  have hVpos : 0 < (k + 1 : ℝ) * Real.exp (5 * h) := by positivity
  exact finite_survival_of_moments X hX hΩ hμpos hmean hsecondpos hsecond hVpos

theorem critical_survival_from_exp_moments
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (X : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω)
    (hΩ : Fintype.card Ω ≠ 0)
    (k : ℕ) (h : ℝ)
    (hmean : Real.exp (-h) ≤ finiteAverage X)
    (hsecond : finiteAverage (fun ω ↦ X ω ^ 2) ≤
      (k + 1 : ℝ) * Real.exp (5 * h)) :
    finiteProbability (fun ω ↦ X ω > 0) ≥
      Real.exp (-7 * h) / (k + 1 : ℝ) := by
  have hmain := critical_survival_from_moments X hX hΩ k h hmean hsecond
  have hk : (0 : ℝ) < k + 1 := by positivity
  have he : Real.exp (5 * h) ≠ 0 := ne_of_gt (Real.exp_pos _)
  have heq : (Real.exp (-h)) ^ 2 / ((k + 1 : ℝ) * Real.exp (5 * h)) =
      Real.exp (-7 * h) / (k + 1 : ℝ) := by
    field_simp [he, ne_of_gt hk]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
  rw [← heq]
  exact hmain

end GaussianBRW
