import DetANN.Cyclic

/-!
The Gram matrix entries for blocks in distinct batches are bounded by the
product test. For a single batch the rows are disjoint, which gives
a dimension-free bound for the off-diagonal entries.
-/
open Finset Real
namespace DetANN.Blocks

variable {K J T X : Type*}
variable [AddCommGroup J] [Fintype J] [DecidableEq J]

def restrict (h : K × T → J) (p : T × J) (x : K × J → Bool) : K → Bool :=
  fun k => x (k,p.2+h (k,p.1))

noncomputable def errorVec (h : K × T → J) (p : T × J) (x : K × J → Bool) :
    Vec (K × J) :=
  fun z => weight p.2 (h (z.1,p.1)) z.2 * bitSign (x z)

theorem weight_abs (j u a : J) : |(weight j u a:ℝ)| ≤ Fintype.card J := by
  have hh : (1:ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos
  rw [weight]
  split <;> push_cast <;> exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem abs_sign (b : Bool) : |bitSign b| = 1 := by cases b <;> norm_num [bitSign]

theorem abs_error (h : K × T → J) (p : T × J) (x : K × J → Bool) (z : K × J) :
    |errorVec h p x z| = |(weight p.2 (h (z.1,p.1)) z.2:ℝ)| := by
  rw [errorVec,abs_mul,abs_sign,mul_one]

theorem row_mass (j u : J) : ∑ a : J, |(weight j u a:ℝ)| ≤ 2 * Fintype.card J := by
  calc
    _ ≤ ∑ a : J, ((if j+u = a then (Fintype.card J:ℝ) else 0)+1) := by
      apply sum_le_sum
      intro a _
      unfold weight
      split <;> push_cast <;> exact abs_le.mpr
        ⟨by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card J)],by linarith⟩
    _ = _ := by simp [sum_add_distrib,two_mul]

variable [Fintype K]

theorem diagonal (h : K × T → J) (p : T × J) (x y : K × J → Bool) :
    |ip (errorVec h p x) (errorVec h p y)| ≤
      2 * Fintype.card J * (Fintype.card K * (Fintype.card J:ℝ)) := by
  rw [ip]
  apply le_trans (abs_sum_le_sum_abs _ _)
  rw [Fintype.sum_prod_type]
  apply le_trans (b := ∑ _ : K, 2 * (Fintype.card J:ℝ) * Fintype.card J)
  · apply sum_le_sum
    intro k _
    simp only [abs_mul,abs_error]
    apply le_trans _ (mul_le_mul_of_nonneg_right (row_mass p.2 (h (k,p.1))) (Nat.cast_nonneg _))
    rw [sum_mul]
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (weight_abs _ _ _) (abs_nonneg _)
  · simp only [sum_const,card_univ,nsmul_eq_mul]
    exact le_of_eq (by ring)

theorem same_row {i j : J} (h : i ≠ j) (u : J) :
    ∑ a : J, |(weight i u a:ℝ)| * |(weight j u a:ℝ)| ≤ 3 * Fintype.card J := by
  have hn : i + u ≠ j + u := by simpa
  have hh (a : J) : |(weight i u a:ℝ)| * |(weight j u a:ℝ)| ≤
      (if i+u = a then (Fintype.card J:ℝ) else 0) +
      (if j+u = a then (Fintype.card J:ℝ) else 0) + 1 := by
    by_cases hi : i+u = a
    · have hj : j+u ≠ a := by rw [← hi]; exact hn.symm
      simpa only [weight,if_pos hi,if_neg hj,Rat.cast_sub,Rat.cast_natCast,Rat.cast_zero,
        Rat.cast_one,Rat.cast_neg,zero_sub,abs_neg,abs_one,mul_one,add_zero] using
        (weight_abs i u a).trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
    by_cases hj : j+u = a
    · simpa only [weight,if_pos hj,if_neg hi,Rat.cast_sub,Rat.cast_natCast,Rat.cast_zero,
        Rat.cast_one,Rat.cast_neg,zero_sub,abs_neg,abs_one,one_mul,zero_add] using
        (weight_abs j u a).trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
    simp [weight,hi,hj]
  apply le_trans (sum_le_sum (s := univ) (fun a _ => hh a))
  simp [sum_add_distrib]
  linarith

theorem within {p q : T × J} (hp : p.1 = q.1) (hne : p ≠ q) (h : K × T → J)
    (x y : K × J → Bool) :
    |ip (errorVec h p x) (errorVec h q y)| ≤
      3 * (Fintype.card K * (Fintype.card J:ℝ)) := by
  have hj : p.2 ≠ q.2 := fun hh => hne (Prod.ext hp hh)
  rw [ip]
  apply le_trans (abs_sum_le_sum_abs _ _)
  rw [Fintype.sum_prod_type]
  simp only [abs_mul,abs_error,hp]
  apply le_trans (sum_le_sum (s := univ) fun k _ => same_row hj (h (k,q.1)))
  simp only [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

variable [Fintype T] [DecidableEq T] [DecidableEq K]

theorem term_ip (P : X → K × J → Bool) (h : K × T → J) (sg : Bool)
    {p q : T × J} (hp : p.1 ≠ q.1) (x y : X) :
    (∑ k, (term P univ h (sg,p,q,x,y) k:ℝ)) =
      bitSign sg * ip (errorVec h p (P x)) (errorVec h q (P y)) := by
  simp only [term,if_neg hp,ip,Fintype.sum_prod_type,errorVec,piece,exposed,mem_univ,
    if_true,Rat.cast_sum,Rat.cast_mul,Rational.cast_sign,mul_sum]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro a _
  ring

theorem term_abs (P : X → K × J → Bool) (h : K × T → J) (test : Test T J X) (k : K) :
    |(term P univ h test k:ℝ)| ≤ (Fintype.card J:ℝ)^3 := by
  rcases test with ⟨sg,p,q,x,y⟩
  by_cases hp : p.1 = q.1
  · simp only [term,if_pos hp,Rat.cast_zero,abs_zero]
    positivity
  simp only [term,if_neg hp,Rat.cast_sum]
  apply le_trans (abs_sum_le_sum_abs _ _)
  simp only [piece,exposed,mem_univ,if_true,Rat.cast_mul,Rational.cast_sign,abs_mul,abs_sign,one_mul]
  apply le_trans (sum_le_sum (s := univ) (fun a _ => mul_le_mul
    (weight_abs p.2 (h (k,p.1)) a) (weight_abs q.2 (h (k,q.1)) a) (abs_nonneg _) (by positivity)))
  simp only [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

variable [Fintype X]

structure Bounds (K J T X : Type*) [Fintype K] [Fintype J] [Fintype T] [Fintype X]
    (α : ℚ) (β : ℝ) : Prop where
  pos : 0 < (α:ℝ)
  small : (α:ℝ)*(Fintype.card J:ℝ)^3 ≤ 1/2
  scale : 4*(α:ℝ)*((Fintype.card J:ℝ)^3)^2 ≤ β*Fintype.card J
  log : Real.log (Fintype.card (Test T J X)) <
    (Fintype.card K:ℝ)*((α:ℝ)*(β*Fintype.card J)/2)

theorem cross_bound {α : ℚ} {β : ℝ} (hb : Bounds K J T X α β)
    (P : X → K × J → Bool) (h : K × T → J)
    (hs : score P α univ h ≤ (Fintype.card (Test T J X):ℚ))
    {p q : T × J} (hp : p.1 ≠ q.1) (x y : X) :
    |ip (errorVec h p (P x)) (errorVec h q (P y))| ≤
      β * (Fintype.card K * (Fintype.card J:ℝ)) := by
  have hu (sg : Bool) := by
    let a : Test T J X := (sg,p,q,x,y)
    have hh : (charge P α univ h a:ℝ) ≤ Fintype.card (Test T J X) := by
      apply le_trans _ (Rat.cast_le (K := ℝ) |>.mpr hs |>.trans_eq (Rat.cast_natCast _))
      rw [score,Rat.cast_sum]
      apply single_le_sum (f := fun t => (charge P α univ h t:ℝ)) _ (mem_univ a)
      intro test _
      simp only [charge,Rat.cast_prod,Rat.cast_add,Rat.cast_one,Rat.cast_mul]
      exact (product_pos hb.pos hb.small _ (term_abs P h test)).le
    simp only [charge,Rat.cast_prod,Rat.cast_add,Rat.cast_one,Rat.cast_mul] at hh
    exact product_test hb.pos hb.small hb.scale hb.log _ (term_abs P h a) hh
  have h₁ := hu true
  have h₂ := hu false
  rw [term_ip P h true hp,bitSign,if_pos rfl] at h₁
  rw [term_ip P h false hp,bitSign,if_neg (by decide : ¬ false = true)] at h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end DetANN.Blocks
