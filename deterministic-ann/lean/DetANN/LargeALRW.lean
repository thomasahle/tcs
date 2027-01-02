import DetANN.LargeRate

/-!
A uniform deterministic Hamming structure with explicit dimension and
radius dependence. The counters include all parity and tournament levels.
The powers of nD allow an arbitrarily small positive constant η.
-/
noncomputable section
open Real Filter Topology DetANN.Blocks DetANN.Sizes
namespace DetANN.Large

variable {n D p r k a g : ℕ} {c γ u q η : ℝ} {S : Store n D}

structure Efficient (P : Rational.Words n D) (c u q η : ℝ) (r : ℕ) (S : Store n D) : Prop where
  correct : Correct P c r S
  space : (S.cells:ℝ) ≤ ((n:ℝ)*D)^η * (n*D + (n:ℝ)^(1+u)*r)
  query (y : Fin D → Bool) : (S.ticks y:ℝ) ≤ ((n:ℝ)*D)^η * (D + (n:ℝ)^q*r)

theorem scan_efficient (hc : 1 < c) (hn : 0 < n) (hd : 0 < D)
    (hh : 8*(n:ℝ) ≤ ((n:ℝ)*D)^η) (P : Rational.Words n D) :
    Efficient P c u q η r .scan := by
  obtain ⟨hl,ht⟩ := scan_counts hn hd
  have he {x : ℕ} (hx : x ≤ 8*n*D) :
      (x:ℝ) ≤ ((n:ℝ)*D)^η * D :=
    (show (x:ℝ) ≤ 8*n*D by exact_mod_cast hx).trans
      (mul_le_mul_of_nonneg_right hh (by positivity))
  refine ⟨correct_scan hc P _,(he hl).trans ?_,fun y => (he (ht y)).trans ?_⟩
  · have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    exact mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left (Nat.cast_nonneg D) hn').trans
      (le_add_of_nonneg_right (by positivity))) (by positivity)
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

theorem efficient_of_counts (hn : 0 < n) (hd : 0 < D) (hη : 0 < η) {P : Rational.Words n D}
    (hc : Correct P c r S) (hf : (factor p:ℝ) ≤ (n:ℝ)^(η/2))
    (hs : Counts S p r ((n:ℝ)^(1+u+η/2)) ((n:ℝ)^(q+η/2))) :
    Efficient P c u q η r S :=
  ⟨hc,hs.space.trans (grow hη hn hd _ hf (by positivity) _),
    fun y => (hs.query y).trans (grow hη hn hd _ hf (by positivity) _)⟩

theorem algorithm_alrw (hc : 1 < c) (hu : 0 ≤ u) (hq : 0 ≤ q)
    (hb : √(2*c-1) ≤ c*√q + (c-1)*√u) (hη : 0 < η) :
    let a := 1-1/c
    let γ := ratio a u
    ∀ᶠ n : ℕ in atTop, ∀ D r : ℕ, 0 < r → r ≤ D → ∀ P : Rational.Words n D,
      Efficient P c u q η r (assemble (mesh a (scale n)) (mesh γ (scale n)) ⌈c+2⌉₊ r P) := by
  intro a γ
  have he : 0 < η/2 := by linarith
  filter_upwards [eventual_window hc (Nat.le_ceil _),eventual_cut hc,
    eventual_leaves hc hu hq hb he,factor_small he,enough_scale hη]
    with n hw ha hl hf hs
  intro D r hr hr' P
  have hd := hr.trans_le hr'
  by_cases hD : D ≤ 2^((size (power (scale n)))^2)
  · have hK := Nat.mul_pos hw.pos hr
    have hm : canBuild n D (power (scale n)) (mesh a (scale n)) ⌈c+2⌉₊ r :=
      ⟨hw.pop,hw.max,hw.large,ha,hw.room,hK,hr',hD⟩
    refine efficient_of_counts hw.pop hd hη (assemble_correct hc (Nat.le_ceil _) γ _ _) hf ?_
    rw [assemble,dif_pos hm]
    exact build_counts hw P hK hr' hD (hl hw.toBase)
  · have hm : ¬ canBuild n D (power (scale n)) (mesh a (scale n)) ⌈c+2⌉₊ r :=
      fun h => hD h.2.2.2.2.2.2.2
    rw [assemble,dif_neg hm]
    exact scan_efficient hc hw.pop hd (huge hw.pop hw.max (lt_of_not_ge hD) hη hs) P

/-- All Boolean dimensions and every positive integer radius up to D.
The construction is a single executable function of the two rational
parameters, the radius and the data. -/
theorem index_alrw {c u : ℚ} (hc : 1 < (c:ℝ)) (hu : 0 ≤ (u:ℝ)) (hq : 0 ≤ q)
    (hb : √(2*(c:ℝ)-1) ≤ (c:ℝ)*√q + ((c:ℝ)-1)*√(u:ℝ)) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ D r : ℕ, 0 < r → r ≤ D → ∀ P : Rational.Words n D,
      Efficient P c u q η r (index c u r P) := by
  filter_upwards [algorithm_alrw hc hu hq hb hη] with n hh
  intro D r hr hr' P
  rw [index,Rational.first_eq,Rational.second_eq hc hu,coefficient_cast]
  exact hh _ _ hr hr' P

end DetANN.Large
