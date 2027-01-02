import DetANN.Recipe

/-!
Derive the two indices from rational c and rational update exponent u,
including the case where the optimal ratio is irrational. A bounded
search compares squares only after checking the sign of the difference.
-/
open DetANN.Sizes
namespace DetANN.Rational

def first (c : ℚ) (t : ℕ) := ⌊(1-1/c)*(t:ℚ)^2⌋₊

def below (a u : ℚ) (t i : ℕ) : Bool :=
  decide ((i:ℚ) ≤ a*(t:ℚ)^2 ∨ ((i:ℚ)-a*(t:ℚ)^2)^2 ≤ u*(1-a^2)*((t:ℚ)^2)^2)

def second (c u : ℚ) (t : ℕ) :=
  let a := 1-1/c
  Nat.findGreatest (fun i => below a u t i = true) ⌊(1/a)*(t:ℚ)^2⌋₊

open Real
variable {c u : ℚ} {t : ℕ}

theorem first_eq (c : ℚ) (t : ℕ) : first c t = mesh (1-1/(c:ℝ)) t := by
  rw [first,floor_cast]
  simp [mesh]

theorem below_spec {a : ℚ} (ha : 0 ≤ (a:ℝ)) (hl : (a:ℝ) < 1)
    (hu : 0 ≤ (u:ℝ)) (t i : ℕ) :
    below a u t i = true ↔ (i:ℝ) ≤ ((a:ℝ) + √(u:ℝ) * √(1-(a:ℝ)^2))*(t:ℝ)^2 := by
  have hd := denom_pos ha hl
  have hh : √((u:ℝ)*(1-(a:ℝ)^2)*((t:ℝ)^2)^2) = √(u:ℝ)*√(1-(a:ℝ)^2)*(t:ℝ)^2 := by
    rw [sqrt_mul (by positivity),sqrt_mul hu,sqrt_sq (by positivity)]
  rw [below,decide_eq_true_eq,← Rat.cast_le (K := ℝ),← Rat.cast_le (K := ℝ)
    (p := ((i:ℚ)-a*(t:ℚ)^2)^2)]
  push_cast
  rw [add_mul,← hh,← sub_le_iff_le_add']
  rcases le_total (i:ℝ) ((a:ℝ)*(t:ℝ)^2) with hi|hi
  · exact iff_of_true (Or.inl hi) ((sub_nonpos.mpr hi).trans (sqrt_nonneg _))
  · rw [le_sqrt (sub_nonneg.mpr hi) (by positivity)]
    exact ⟨fun h => h.elim (fun h' => by rw [le_antisymm h' hi,sub_self,zero_pow (by decide : 2 ≠ 0)]; positivity) id,
      Or.inr⟩

theorem second_eq (hc : 1 < (c:ℝ)) (hu : 0 ≤ (u:ℝ)) (t : ℕ) :
    second c u t = mesh (ratio (1-1/(c:ℝ)) (u:ℝ)) t := by
  let a : ℚ := 1-1/c
  have he : (a:ℝ) = 1-1/(c:ℝ) := by simp [a]
  obtain ⟨hp,hl⟩ := angle_range hc he
  let x := ((a:ℝ) + √(u:ℝ) * √(1-(a:ℝ)^2))*(t:ℝ)^2
  let y := (1/(a:ℝ))*(t:ℝ)^2
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have hh : ⌊(1/a)*(t:ℚ)^2⌋₊ = ⌊y⌋₊ := by rw [floor_cast]; simp [y]
  rw [← he,mesh,ratio,min_mul_of_nonneg _ _ (by positivity)]
  change Nat.findGreatest (fun i => below a u t i = true) ⌊(1/a)*(t:ℚ)^2⌋₊ = ⌊min x y⌋₊
  rw [hh,Nat.findGreatest_eq_iff]
  have hm := Nat.floor_le (le_min hx hy)
  refine ⟨Nat.floor_mono (min_le_right _ _),fun _ =>
    (below_spec hp.le hl hu t _).mpr (hm.trans (min_le_left _ _)),?_⟩
  intro i hi hy' h
  exact hi.not_ge (Nat.le_floor (le_min ((below_spec hp.le hl hu t i).mp h)
    ((Nat.le_floor_iff hy).mp hy')))

end DetANN.Rational
