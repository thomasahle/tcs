import Mathlib.Data.Real.Basic
import BRW.PaleyZygmund
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Std.Tactic
namespace GaussianBRW

/-!
Finite bookkeeping for the lowest-common-ancestor decomposition.

The probabilistic estimates in the paper are attached to a pair of leaves
through the depth of their common prefix. This file isolates the purely
combinatorial part. It deliberately makes no claim about Gaussian measures.
-/

theorem prefix_pair_count (B k i : ℕ) (hi : i ≤ k) :
    B ^ i * (B ^ (k - i)) ^ 2 = B ^ (2 * k - i) := by
  rw [← Nat.pow_mul, ← Nat.pow_add]
  congr 1
  omega

theorem lca_pair_count (B k i : ℕ) (hi : i < k) :
    B ^ i * (B - 1) * (B ^ (k - i - 1)) ^ 2 ≤ B ^ (2 * k - i) := by
  have hB : B - 1 ≤ B := Nat.sub_le _ _
  have hki : k - i - 1 + 1 = k - i := by omega
  have hprod₁ : B ^ i * (B - 1) * (B ^ (k - i - 1)) ^ 2
      ≤ B ^ i * B * (B ^ (k - i - 1)) ^ 2 := by
    gcongr
  have hpow : B * (B ^ (k - i - 1)) ^ 2
      ≤ (B ^ (k - i - 1 + 1)) ^ 2 := by
    rw [Nat.pow_succ]
    have hBsq : B ≤ B ^ 2 := by nlinarith
    calc
      B * (B ^ (k - i - 1)) ^ 2
          ≤ B ^ 2 * (B ^ (k - i - 1)) ^ 2 := by gcongr
      _ = (B ^ (k - i - 1) * B) ^ 2 := by ring
  have hprod₂ : B ^ i * B * (B ^ (k - i - 1)) ^ 2
      ≤ B ^ i * (B ^ (k - i)) ^ 2 := by
    calc
      B ^ i * B * (B ^ (k - i - 1)) ^ 2
          ≤ B ^ i * (B ^ (k - i - 1 + 1)) ^ 2 := by
            simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (B ^ i) hpow
      _ = B ^ i * (B ^ (k - i)) ^ 2 := by rw [hki]
  calc
    B ^ i * (B - 1) * (B ^ (k - i - 1)) ^ 2
        ≤ B ^ i * B * (B ^ (k - i - 1)) ^ 2 := hprod₁
    _ ≤ B ^ i * (B ^ (k - i)) ^ 2 := hprod₂
    _ = B ^ (2 * k - i) := prefix_pair_count B k i (Nat.le_of_lt hi)

theorem critical_pair_cancellation (B k i : ℕ) (hi : i ≤ k) :
    B ^ (2 * k - i) * B ^ i = B ^ (2 * k) := by
  rw [← Nat.pow_add]
  congr 1
  omega

/- A convenient abstract form of the second-moment step. The hypotheses
record the lower bound on the first moment and upper bound on the second
moment that the Gaussian tube calculation supplies. -/
theorem finite_survival_of_moments
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (X : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω)
    (hΩ : Fintype.card Ω ≠ 0)
    {μ V : ℝ} (hμpos : 0 < μ) (hμ : μ ≤ finiteAverage X)
    (hV0 : 0 < finiteAverage (fun ω ↦ X ω ^ 2))
    (hV : finiteAverage (fun ω ↦ X ω ^ 2) ≤ V)
    (hVpos : 0 < V) :
    (finiteProbability (fun ω ↦ X ω > 0) : ℝ) ≥ μ ^ 2 / V := by
  have hmean : 0 < finiteAverage X := lt_of_lt_of_le hμpos hμ
  have hpz := finite_paley_zygmund X hX hΩ hmean
  have hsq_nonneg : 0 ≤ finiteAverage (fun ω ↦ X ω ^ 2) := by
    unfold finiteAverage
    positivity
  have hratio : (finiteAverage X) ^ 2 / finiteAverage (fun ω ↦ X ω ^ 2)
      ≥ (finiteAverage X) ^ 2 / V := by
    rw [ge_iff_le]
    apply (div_le_div_iff₀ hVpos hV0).mpr
    nlinarith
  calc
    μ ^ 2 / V ≤ (finiteAverage X) ^ 2 / V := by
      gcongr
    _ ≤ (finiteAverage X) ^ 2 / finiteAverage (fun ω ↦ X ω ^ 2) := hratio
    _ ≤ finiteProbability (fun ω ↦ X ω > 0) := hpz

end GaussianBRW
