import DetANN.ParityValues

/-!
Product tests give simultaneous upper bounds on all signed statistics.
We use |z| ≤ 2 and multiplier β/16, so Tβ²/32 pays for log test count.
-/
noncomputable section
open Real Finset
namespace DetANN.Parity

variable {T I B X : Type*} [DecidableEq T] [DecidableEq I] [DecidableEq B]
variable [Fintype I] [Fintype B] [Nonempty B]

omit [DecidableEq B] [Nonempty B] in
theorem chi_bounds (hb : 2 ≤ (Fintype.card B:ℝ)) (f : ℕ) :
    0 ≤ characteristic B f ∧ characteristic B f ≤ 1 := by
  have hh : 0 ≤ 1-2/(Fintype.card B:ℝ) :=
    sub_nonneg.mpr (div_le_one_of_le₀ hb (by positivity))
  exact ⟨pow_nonneg hh _,pow_le_one₀ hh (sub_le_self _ (by positivity))⟩

omit [DecidableEq B] [Nonempty B] [DecidableEq I] in
theorem initial_abs (hb : 2 ≤ (Fintype.card B:ℝ)) (x y : I → Bool) (a : Option I) :
    |firstValue B x y a| ≤ 1 := by
  have hh := chi_bounds hb (hamming x y)
  cases a <;> simp [firstValue,abs_of_nonneg hh.1,hh.2]

omit [DecidableEq I] in
theorem final_abs (x y : I → Bool) (a : Option I) (g : I → B) :
    |lastValue x y a g| ≤ 1 := by
  cases a with
  | none =>
    have hp : (0:ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
    have hh : (hamming (encode g x) (encode g y):ℝ) ≤ Fintype.card B := by
      rw [dist_card,Nat.cast_le]
      exact card_le_univ _
    rw [lastValue]
    refine abs_le.mpr ⟨?_,sub_le_self _ (by positivity)⟩
    rw [le_sub_comm,div_le_iff₀ hp]
    linarith
  | some i =>
    rw [lastValue]
    exact abs_le.mpr ⟨by linarith [diff_nonneg (encode g x (g i)) (encode g y (g i))],
      by linarith [diff_le (encode g x (g i)) (encode g y (g i))]⟩

variable [Fintype T]

theorem shift_abs (hb : 2 ≤ (Fintype.card B:ℝ)) (P : X → I → Bool) (h : T × I → B)
    (v : Test X I) (t : T) : |(shift P univ h v t:ℝ)| ≤ 2 := by
  have ht (x y : I → Bool) (a : Option I) (ha : Matches x y a) :
      |(stat x y a univ h t:ℝ)-(stat x y a ∅ h t:ℝ)| ≤ 2 := by
    rw [initial ha,final_value ha]
    exact (abs_sub _ _).trans ((add_le_add (final_abs _ _ _ _)
      (initial_abs hb _ _ _)).trans (by norm_num))
  obtain ⟨x,y,_|i⟩ := v
  · simp only [shift,Rat.cast_sub]
    exact ht _ _ _ (by simp [Matches])
  · simp only [shift,Rat.cast_sub]
    rw [omit_coordinate (P x) (P y),omit_coordinate (P x) (P y)]
    exact ht _ _ _ (by simp [Matches])

variable [Fintype X] {α : ℚ} {β : ℝ}

structure Budget (T I B X : Type*) [Fintype T] [Fintype I] [Fintype B] [Fintype X]
    (α : ℚ) (β : ℝ) : Prop where
  buckets : 2 ≤ (Fintype.card B:ℝ)
  pos : 0 < (α:ℝ)
  small : (α:ℝ)*2 ≤ 1/2
  sufficient : 4*(α:ℝ)*2^2 ≤ β
  tests : log (Fintype.card (Test X I)) < Fintype.card T * ((α:ℝ)*β/2)

def family (h : T × I → B) (t : T) (i : I) := h (t,i)

theorem measured (P : X → I → Bool) (h : T × I → B)
    (hs : score P α univ h ≤ (Fintype.card (Test X I):ℚ)) (hb : Budget T I B X α β)
    (x y : X) (a : Option I) (ha : Matches (P x) (P y) a) :
    ∑ t, lastValue (P x) (P y) a (family h t) ≤
      Fintype.card T * (firstValue B (P x) (P y) a + β) := by
  let v : Test X I := (x,y,a)
  have he : ∏ t, (1+(α:ℝ)*(shift P univ h v t:ℝ)) ≤ Fintype.card (Test X I) := by
    refine le_trans ?_ ((Rat.cast_le (K := ℝ) |>.mpr hs).trans_eq (Rat.cast_natCast _))
    simp only [score,Rat.cast_sum,Rat.cast_prod,Rat.cast_add,Rat.cast_one,Rat.cast_mul]
    apply single_le_sum (f := fun u => ∏ t, (1+(α:ℝ)*(shift P univ h u t:ℝ))) _ (mem_univ v)
    exact fun u _ => (Blocks.product_pos hb.pos hb.small _ (shift_abs hb.buckets P h u)).le
  have hh := Blocks.product_test hb.pos hb.small hb.sufficient hb.tests _
    (shift_abs hb.buckets P h v) he
  simp only [v,shift,Rat.cast_sub,final_value ha,initial ha,sum_sub_distrib,
    sum_const,card_univ,nsmul_eq_mul] at hh
  unfold family
  linarith

end DetANN.Parity
