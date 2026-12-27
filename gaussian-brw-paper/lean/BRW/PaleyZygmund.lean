import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace GaussianBRW

/-! A fully checked finite form of the second-moment step used for critical
survival.  The analytic part of the paper supplies the first and second
moments of the leaf count.  This lemma turns those moments into a survival
probability without any probabilistic axiom. -/

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

def finiteAverage (f : Ω → ℝ) : ℝ :=
  (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, f ω

def finiteProbability (p : Ω → Prop) [DecidablePred p] : ℝ :=
  finiteAverage (fun ω ↦ if p ω then 1 else 0)

theorem finiteProbability_eq_card_div (p : Ω → Prop) [DecidablePred p]
    (hΩ : Fintype.card Ω ≠ 0) :
    finiteProbability p = (Fintype.card {ω : Ω // p ω} : ℝ) /
      Fintype.card Ω := by
  classical
  unfold finiteProbability finiteAverage
  rw [← Fintype.card_subtype_iff p]
  simp only [Fintype.card_coe]
  rw [Finset.sum_boole]
  · simp [hΩ]
  · intro ω
    rfl

theorem finite_paley_zygmund (X : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω)
    (hΩ : Fintype.card Ω ≠ 0) (hμ : 0 < finiteAverage X) :
    finiteProbability (fun ω ↦ X ω > 0) ≥
      (finiteAverage X) ^ 2 / finiteAverage (fun ω ↦ X ω ^ 2) := by
  classical
  let s : Finset Ω := Finset.univ.filter (fun ω ↦ X ω > 0)
  let n : ℝ := Fintype.card Ω
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast Fintype.card_pos_iff.mpr hΩ
  have hs_nonneg : 0 ≤ (s.card : ℝ) := by positivity
  have hsum : (∑ ω, X ω) = ∑ ω in s, X ω := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro ω hω hnot
    simp only [Finset.mem_univ, true_and, Finset.mem_filter, not_and, not_lt] at hnot
    have : X ω = 0 := le_antisymm (not_lt.mp hnot) (hX ω)
    simp [this]
  have hsum_sq : (∑ ω in s, X ω) ^ 2 ≤
      (s.card : ℝ) * ∑ ω in s, X ω ^ 2 := by
    exact sq_sum_le_card_mul_sum_sq
  have hsum_sq_all : (∑ ω in s, X ω ^ 2) ≤ ∑ ω, X ω ^ 2 := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun ω _ ↦ sq_nonneg (X ω))
  have hsum_pos : 0 < ∑ ω, X ω := by
    unfold finiteAverage at hμ
    have : 0 < (Fintype.card Ω : ℝ)⁻¹ := by positivity
    nlinarith [hμ]
  have hsq_pos : 0 < ∑ ω, X ω ^ 2 := by
    by_contra hnz
    have hz : ∑ ω, X ω ^ 2 = 0 := le_antisymm (le_of_not_gt hnz)
      (Finset.sum_nonneg fun ω _ ↦ sq_nonneg (X ω))
    have hall : ∀ ω, X ω = 0 := by
      intro ω
      have hterm : X ω ^ 2 ≤ ∑ ω, X ω ^ 2 := Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ω)
      have : X ω ^ 2 = 0 := le_antisymm (hz ▸ hterm) (sq_nonneg _)
      nlinarith
    exact hsum_pos.not_le (by simpa [hall] using (Finset.sum_const_zero : (∑ _ : Ω, (0 : ℝ)) = 0))
  rw [finiteProbability_eq_card_div (fun ω ↦ X ω > 0) hΩ]
  unfold finiteAverage
  simp only [Fintype.card_subtype_iff, Fintype.card_coe]
  have hcard : (Fintype.card {ω : Ω // X ω > 0} : ℝ) = s.card := by
    simp [s]
  rw [hcard]
  dsimp [n] at hn
  rw [hsum]
  have hleft : (s.card : ℝ) / n ≥
      (∑ ω in s, X ω) ^ 2 / (n ^ 2 * ∑ ω, X ω ^ 2) := by
    apply (div_le_div_iff₀ hn (mul_pos (sq_pos_of_pos hn) hsq_pos)).mpr
    nlinarith [hsum_sq_all]
  have havg : finiteAverage X = n⁻¹ * ∑ ω, X ω := rfl
  have havg2 : finiteAverage (fun ω ↦ X ω ^ 2) = n⁻¹ * ∑ ω, X ω ^ 2 := rfl
  rw [havg, havg2]
  field_simp [ne_of_gt hn, ne_of_gt hsq_pos]
  nlinarith [hleft]

end GaussianBRW
