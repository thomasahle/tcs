import DetANN.Finite

/-!
A tournament compares candidates on short blocks. Each judge votes
once per level. One strict majority of judges approximating every
score suffices, even if those judges nominated different candidates.
-/
namespace DetANN.Blocks

variable {J X : Type*}

def duel (price : J → X → ℕ) (l : List J) (x y : X) :=
  if l.length ≤ 2*l.countP (fun j => decide (price j x ≤ price j y)) then x else y

def play (fallback : X) (candidate : J → X) (price : J → X → ℕ) :
    ℕ → List J → X
  | 0, l => l.head?.elim fallback candidate
  | h+1, l =>
    let k := l.length / 2
    duel price l (play fallback candidate price h (l.take k))
      (play fallback candidate price h (l.drop k))

def votes : ℕ → List J → ℕ
  | 0, _ => 0
  | h+1, l =>
    let k := l.length / 2
    l.length + votes h (l.take k) + votes h (l.drop k)

theorem votes_eq (h : ℕ) (l : List J) : votes h l = h*l.length := by
  induction h generalizing l with
  | zero => simp [votes]
  | succ h ih =>
    rw [votes]
    rw [ih,ih,add_assoc,← Nat.mul_add,← List.length_append,List.take_append_drop]
    rw [Nat.succ_mul,add_comm]

def majority (good : J → Bool) (l : List J) := l.length < 2*l.countP good

theorem majority_split {good : J → Bool} {l : List J} (hg : majority good l) (k : ℕ) :
    majority good (l.take k) ∨ majority good (l.drop k) := by
  unfold majority at *
  rw [← List.take_append_drop k l,List.length_append,List.countP_append] at hg
  omega

theorem count_neg (f : J → Bool) (l : List J) :
    l.countP (fun j => !f j) + l.countP f = l.length := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    cases h : f j <;> simp [h] <;> omega

variable {price : J → X → ℕ} {value : X → ℝ} {e m B : ℝ} {good : J → Bool}

theorem duel_bound (hm : 0 ≤ m) (he : 0 ≤ e)
    (hp : ∀ j, good j = true → ∀ x, |m * price j x - value x| ≤ e)
    (l : List J) (hl : majority good l) (x y : X) :
    value (duel price l x y) ≤ min (value x) (value y) + 2*e := by
  let f := fun j => decide (price j x ≤ price j y)
  have ho {j : J} (hj : good j = true) (a b : X) (hab : price j a ≤ price j b) :
      value a ≤ value b + 2*e := by
    have hh := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hab) hm
    linarith [(abs_le.mp (hp j hj a)).1,(abs_le.mp (hp j hj b)).2]
  unfold majority at hl
  rw [duel, ← min_add_add_right]
  split
  next h =>
    refine le_min (by linarith) ?_
    by_contra! hbad
    have hh : l.countP good ≤ l.countP (fun j => !f j) := by
      apply List.countP_mono_left
      intro j _ hj
      have hn : ¬ price j x ≤ price j y := fun hxy => hbad.not_ge (ho hj x y hxy)
      simp [f,hn]
    change l.length ≤ 2*l.countP f at h
    have := count_neg f l
    omega
  next h =>
    refine le_min ?_ (by linarith)
    by_contra! hbad
    have hh : l.countP good ≤ l.countP f := by
      apply List.countP_mono_left
      intro j _ hj
      exact decide_eq_true <| le_of_not_ge (fun hyx => hbad.not_ge (ho hj y x hyx))
    change ¬ l.length ≤ 2*l.countP f at h
    omega

theorem play_bound {candidate : J → X} (fallback : X) (hm : 0 ≤ m) (he : 0 ≤ e)
    (hp : ∀ j, good j = true → ∀ x, |m * price j x - value x| ≤ e)
    (hc : ∀ j, good j = true → value (candidate j) ≤ B)
    (h : ℕ) (l : List J) (hs : l.length ≤ 2^h) (hl : majority good l) :
    value (play fallback candidate price h l) ≤ B + h * (2*e) := by
  induction h generalizing l with
  | zero =>
    simp only [pow_zero] at hs
    cases l with
    | nil => simp [majority] at hl
    | cons j l =>
      have he : l = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at hs; omega)
      subst l
      have hj : good j = true := by
        by_contra h'
        simp [majority,h'] at hl
      simpa [play] using hc j hj
  | succ h ih =>
    let k := l.length/2
    rw [pow_succ] at hs
    have h₁ : (l.take k).length ≤ 2^h := by rw [List.length_take]; unfold k; omega
    have h₂ : (l.drop k).length ≤ 2^h := by rw [List.length_drop]; unfold k; omega
    rw [play]
    apply le_trans (duel_bound hm he hp l hl _ _)
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    apply add_le_add_left
    rcases majority_split hl k with hL | hR
    · exact (min_le_left _ _).trans (ih _ h₁ hL)
    · exact (min_le_right _ _).trans (ih _ h₂ hR)

end DetANN.Blocks
