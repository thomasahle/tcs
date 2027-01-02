import DetANN.Subpoly

/-!
The three concrete points of the ALRW tradeoff and the leading
Hamming exponents in the related work section. The comparison uses
the formulas in Ahle (arXiv:1704.02054v3), Theorem 1 and Corollary 1.
The earlier algorithm and its lower-order terms are outside this module.
-/
noncomputable section
open Real Filter Topology
namespace DetANN

namespace Bundle
variable {c u : ℚ} {q : ℝ}

/-- The statement on the actual stored index for a particular choice
of rational parameters and a real query exponent. -/
def Attains (c u : ℚ) (q : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ D : ℕ,
    0 < D → (D:ℝ) ≤ (n:ℝ)^(min (η/5) 1) → ∀ P : Rational.Words n D,
      Efficient (index c u P) P c u q η

theorem point (hc : 1 < (c:ℝ)) (hu : 0 ≤ (u:ℝ)) (hq : 0 ≤ q)
    (hb : √(2*(c:ℝ)-1) ≤ (c:ℝ)*√q + ((c:ℝ)-1)*√(u:ℝ)) :
    Attains c u q := fun _ hη => index_alrw hc hu hq hb hη

theorem balanced_index (hc : 1 < (c:ℝ)) :
    Attains c (1/(2*c-1)) (1/(2*(c:ℝ)-1)) := by
  have hp : 0 < 2*(c:ℝ)-1 := by linarith
  have he : (↑(1/(2*c-1):ℚ):ℝ) = 1/(2*(c:ℝ)-1) := by push_cast; rfl
  have ht := alrw hc (a := 1-1/(c:ℝ)) rfl (γ := 1)
    (by linarith [one_div_pos.mpr (show 0 < (c:ℝ) by linarith)])
    (by linarith [one_div_pos.mpr (show 0 < (c:ℝ) by linarith)])
  obtain ⟨hu,hq⟩ := balanced hc rfl
  rw [hu,hq] at ht
  apply point hc
  · rw [he]; positivity
  · positivity
  · rw [he]; exact ht.ge

theorem near_linear_index (hc : 1 < (c:ℝ)) :
    Attains c 0 ((2*(c:ℝ)-1)/(c:ℝ)^2) := by
  have hp : 0 < 2*(c:ℝ)-1 := by linarith
  have h : 0 < (c:ℝ) := by linarith
  apply point hc (by simp) (by positivity)
  rw [sqrt_div hp.le,Real.sqrt_sq h.le]
  push_cast
  field_simp
  simp

theorem subpoly_query_index (hc : 1 < (c:ℝ)) :
    Attains c ((2*c-1)/(c-1)^2) 0 := by
  have hp : 0 < 2*(c:ℝ)-1 := by linarith
  have h : 0 < (c:ℝ)-1 := by linarith
  apply point hc _ le_rfl
  · push_cast
    rw [sqrt_div hp.le,Real.sqrt_sq h.le]
    simp only [sqrt_zero,mul_zero,zero_add]
    field_simp
    exact le_rfl
  · push_cast; positivity

end Bundle

namespace Ahle

/-- Only the leading term in Corollary 1, with z = r/D. -/
def leading (c z : ℝ) := (1-c*z)/(c*(1-z))

variable {c z : ℝ}

theorem gap (hc : 1 < c) (hz : 2*c*z ≤ 1) :
    leading c z - 1/(2*c-1) =
      (c-1)*(1-2*c*z)/(c*(1-z)*(2*c-1)) := by
  have hp : 0 < c := by linarith
  have hd : 0 < 2*c-1 := by linarith
  have hx : 0 < 1-z := by
    by_contra! h
    nlinarith
  unfold leading
  rw [div_sub_div _ _ (mul_pos hp hx).ne' hd.ne']
  congr 1
  ring

theorem strict (hc : 1 < c) (hz : 2*c*z < 1) :
    1/(2*c-1) < leading c z := by
  have hp : 0 < c := by linarith
  have hd : 0 < 2*c-1 := by linarith
  have hx : 0 < 1-z := by
    by_contra! h
    nlinarith
  have h₁ : 0 < c-1 := by linarith
  have h₂ : 0 < 1-2*c*z := by linarith
  rw [← sub_pos, gap hc hz.le]
  positivity

theorem at_half (hc : 1 < c) (hz : 2*c*z = 1) :
    leading c z = 1/(2*c-1) := by
  rw [← sub_eq_zero,gap hc hz.le,hz]
  simp

theorem limit (hc : 1 < c) : Tendsto (leading c) (𝓝 0) (𝓝 (1/c)) := by
  have hp : c ≠ 0 := by linarith
  have he : ContinuousAt (leading c) 0 := by
    unfold leading
    fun_prop (disch := simp [hp])
  simpa [leading] using he.tendsto

theorem figure_six : leading 2 (1/8) - 1/3 = 2/21 := by norm_num [leading]

end Ahle
end DetANN
