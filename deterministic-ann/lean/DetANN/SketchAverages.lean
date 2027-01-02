import DetANN.SketchTest

/-!
The expected number of odd buckets obeys a scalar recurrence. Replacing
one input bit toggles exactly one parity. This gives bounds for the
mean and for the probability of hitting an odd bucket from outside.
-/
noncomputable section
open Real Finset
namespace DetANN.Parity

variable {B : Type*} [Fintype B] {f K : ℕ}

def oddMean (B : Type*) [Fintype B] (f : ℕ) :=
  Fintype.card B * (1 - characteristic B f) / 2

theorem odd_step (hb : 2 ≤ (Fintype.card B:ℝ)) (f : ℕ) :
    oddMean B (f+1) = oddMean B f + characteristic B f := by
  have hp : (0:ℝ) < Fintype.card B := by linarith
  unfold oddMean characteristic
  rw [pow_succ]
  field_simp
  ring

theorem odd_mono (hb : 2 ≤ (Fintype.card B:ℝ)) : Monotone (oddMean B) := by
  apply monotone_nat_of_le_succ
  intro f
  rw [odd_step hb]
  exact le_add_of_nonneg_right (chi_bounds hb _).1

theorem odd_le (hb : 2 ≤ (Fintype.card B:ℝ)) (f : ℕ) : oddMean B f ≤ f := by
  induction f with
  | zero => simp [oddMean,characteristic]
  | succ f ih =>
    rw [odd_step hb,Nat.cast_succ]
    exact add_le_add ih (chi_bounds hb f).2

theorem chi_le (hb : 2 ≤ (Fintype.card B:ℝ)) (f : ℕ) :
    1-characteristic B f ≤ 2*f/(Fintype.card B:ℝ) := by
  rw [le_div_iff₀ (by linarith)]
  linarith [show (Fintype.card B:ℝ) * (1-characteristic B f)/2 ≤ f from odd_le hb f]

theorem odd_ge (hb : 2 ≤ (Fintype.card B:ℝ)) (f : ℕ) :
    (f:ℝ) - (f:ℝ)^2/Fintype.card B ≤ oddMean B f := by
  induction f with
  | zero => simp [oddMean,characteristic]
  | succ f ih =>
    have hp : (0:ℝ) < Fintype.card B := by linarith
    have hu := chi_le hb f
    rw [odd_step hb,Nat.cast_succ]
    field_simp at ih hu ⊢
    linarith

theorem odd_capped (hb : 2 ≤ (Fintype.card B:ℝ)) (f K : ℕ) :
    (min f K:ℝ) - (K:ℝ)^2/Fintype.card B ≤ oddMean B f := by
  have hh : ((min f K:ℕ):ℝ)^2 ≤ (K:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (min_le_right _ _)) 2
  rw [← Nat.cast_min]
  exact (sub_le_sub_left (div_le_div_of_nonneg_right hh (by positivity)) _).trans
    ((odd_ge hb _).trans (odd_mono hb (min_le_left _ _)))

variable {T I X : Type*} [Fintype I] [Fintype T] [Fintype X] [DecidableEq B]

def total (h : T × I → B) (x y : I → Bool) : ℝ :=
  ∑ t, (hamming (encode (family h t) x) (encode (family h t) y):ℝ)

def touch (h : T × I → B) (x y : I → Bool) (i : I) : ℝ :=
  ∑ t, diff (encode (family h t) x (h (t,i))) (encode (family h t) y (h (t,i)))

variable [DecidableEq T] [DecidableEq I] [Nonempty B]
variable {P : X → I → Bool} {h : T × I → B} {α : ℚ} {β : ℝ}

theorem total_ge (hs : score P α univ h ≤ (Fintype.card (Test X I):ℚ))
    (hb : Budget T I B X α β) (x y : X) (K : ℕ) :
    Fintype.card T * ((min (hamming (P x) (P y)) K:ℝ) - (K:ℝ)^2/Fintype.card B -
      β*Fintype.card B/2) ≤ total h (P x) (P y) := by
  have hh := measured P h hs hb x y none (by simp [Matches])
  simp only [lastValue,firstValue,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    mul_one,div_eq_mul_inv,← sum_mul,← mul_sum] at hh
  unfold total
  have hp : (0:ℝ) < Fintype.card B := by linarith [hb.buckets]
  have hl := mul_le_mul_of_nonneg_left (odd_capped hb.buckets (hamming (P x) (P y)) K)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card T))
  unfold oddMean at hl
  field_simp at hh
  linarith

theorem touch_le (hs : score P α univ h ≤ (Fintype.card (Test X I):ℚ))
    (hb : Budget T I B X α β) (x y : X) (i : I) (hi : P x i = P y i) :
    touch h (P x) (P y) i ≤ Fintype.card T *
      ((hamming (P x) (P y):ℝ)/Fintype.card B + β/2) := by
  have hh := measured P h hs hb x y (some i) (by simp [Matches,hi])
  simp only [lastValue,firstValue,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    mul_one,← mul_sum] at hh
  have hl := mul_le_mul_of_nonneg_left (chi_le hb.buckets (hamming (P x) (P y)))
    (Nat.cast_nonneg (α := ℝ) (Fintype.card T))
  unfold touch
  unfold family at *
  simp only [div_eq_mul_inv] at hl ⊢
  linarith

end DetANN.Parity
