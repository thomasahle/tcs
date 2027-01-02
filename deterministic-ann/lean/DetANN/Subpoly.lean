import DetANN.BundleRate

/-!
Radius-free subpolynomial-dimensional Hamming search. The explicit
uniform form gives bounds for all positive D ≤ n^min(η/5,1) and the
sequence form allows arbitrary subpolynomial dimension functions.
-/
noncomputable section
open Real Filter Topology DetANN.Sizes
namespace DetANN.Bundle

variable {c u q η : ℝ}

theorem algorithm_alrw (hc : 1 < c) (hu : 0 ≤ u) (hq : 0 ≤ q)
    (hb : √(2*c-1) ≤ c*√q + (c-1)*√u) (hη : 0 < η) :
    let a := 1-1/c
    let γ := ratio a u
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, 0 < D → (D:ℝ) ≤ (n:ℝ)^(min (η/5) 1) →
      ∀ P : Rational.Words n D,
        Efficient (assemble (mesh a (scale n)) (mesh γ (scale n)) ⌈c+2⌉₊ P) P c u q η := by
  intro a γ
  let δ := min (η/5) 1
  have hd : 0 < δ := lt_min (by positivity) zero_lt_one
  have hs : δ ≤ 1 := min_le_right _ _
  have hm : 5*δ ≤ η := by linarith [show δ ≤ η/5 from min_le_left _ _]
  filter_upwards [Large.algorithm_alrw hc hu hq hb hd,eventually_six hd,
    eventually_gt_atTop (0:ℕ)] with n hi h₆ hn
  intro D hD hdim P
  apply aggregate hn hD hdim h₆ hd hs hm hu hq (assemble_correct hc (Nat.le_ceil _) γ _ hn)
  intro i
  rw [assemble,Blocks.cache_eq]
  exact hi D (i.val+1) (Nat.succ_pos _) (i.isLt.trans_le (max_eq_left hD).le) P

theorem index_alrw {c u : ℚ} (hc : 1 < (c:ℝ)) (hu : 0 ≤ (u:ℝ)) (hq : 0 ≤ q)
    (hb : √(2*(c:ℝ)-1) ≤ (c:ℝ)*√q + ((c:ℝ)-1)*√(u:ℝ)) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, 0 < D → (D:ℝ) ≤ (n:ℝ)^(min (η/5) 1) →
      ∀ P : Rational.Words n D, Efficient (index c u P) P c u q η := by
  filter_upwards [algorithm_alrw hc hu hq hb hη] with n hh
  intro D hD hdim P
  rw [index,Rational.first_eq,Rational.second_eq hc hu,Large.coefficient_cast]
  exact hh _ hD hdim P

/-- Every positive integer dimension function D = n^o(1), with the
same executable algorithm independent of the rate of growth. -/
theorem subpolynomial {c u : ℚ} (hc : 1 < (c:ℝ)) (hu : 0 ≤ (u:ℝ)) (hq : 0 ≤ q)
    (hb : √(2*(c:ℝ)-1) ≤ (c:ℝ)*√q + ((c:ℝ)-1)*√(u:ℝ))
    (D : ℕ → ℕ) (hd : ∀ᶠ n in atTop, 0 < D n)
    (hs : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, (D n:ℝ) ≤ (n:ℝ)^δ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Rational.Words n (D n),
      Efficient (index c u P) P c u q η := by
  filter_upwards [index_alrw hc hu hq hb hη,hd,hs (min (η/5) 1)
    (lt_min (by positivity) zero_lt_one)] with n hi hD hdim
  exact hi _ hD hdim

end DetANN.Bundle
