import DetANN.Tradeoff
import BRW.ResourceAlgebra

/-!
Comparison with the Gaussian branching paper in this repository.
The hypotheses include both endpoints. Only the shared exponent algebra
is used. No stochastic process is imported into the deterministic proof.
-/
noncomputable section
open Real GaussianBRW

namespace DetANN

theorem rate_eq_energy (a γ : ℝ) : rate a 1 γ = energy a γ := by
  unfold rate energy
  ring

/-- On the boundary, the Gaussian exponent L is the two-cap energy J.
The rescaled squared thresholds are exactly 1 and γ². -/
theorem gaussian_parameters {a γ : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hlo : a ≤ γ) (hhi : a * γ ≤ 1) :
    let u := √(updateExp a γ)
    let q := √(queryExp a γ)
    exponentL a u q = energy a γ ∧
    energy a γ * balancedA a u q ^ 2 = 1 ∧
    energy a γ * balancedB a u q ^ 2 = γ^2 ∧
    rate a (balancedA a u q) (balancedB a u q) = 1 := by
  intro u q
  have hd := denom_pos ha.le ha'
  have hu : 0 ≤ u := sqrt_nonneg _
  have hq : 0 ≤ q := sqrt_nonneg _
  have h1 : u^2 = energy a γ - 1 :=
    sq_sqrt (sub_nonneg.mpr (energy_ge_one hd γ))
  have h2 : q^2 = energy a γ - γ^2 :=
    sq_sqrt (sub_nonneg.mpr (energy_ge_sq hd γ))
  have hf : q + a*u = √(1-a^2) := frontier hd hlo hhi
  have hpos : 0 < u+q := by
    have := sqrt_pos_of_pos hd
    nlinarith
  have hL : exponentL a u q = energy a γ := by
    have hg := far_gap a u q (by linarith)
    rw [hf, sq_sqrt hd.le, sub_self, zero_div] at hg
    linarith
  have hA := balanced_data_exponent a u q ha ha' hu hq hpos
  have hB := balanced_query_exponent a u q ha ha' hu hq hpos
  rw [hL, mul_sub, mul_one] at hA hB
  exact ⟨hL, by linarith, by linarith, near_rate a u q ha ha' hu hq hpos⟩

#print axioms gaussian_parameters
end DetANN
