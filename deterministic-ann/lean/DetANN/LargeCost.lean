import DetANN.Large

/-!
Cost of one full structure. Charge the original input, the array of
hash preimages and the padded dimension, then the recursive stage bound.
-/
noncomputable section
open Real DetANN.Blocks DetANN.Parity DetANN.Rational
namespace DetANN.Large

variable {n D p r k a g : ℕ} {c A B : ℝ}

def factor (p : ℕ) := 16 * stretch p * (Blocks.budget p)^(Blocks.depth p)

theorem factor_formula (p : ℕ) :
    factor p = 2^(4+(24+8*p)+(26*p+17)*(64*p)) := by
  rw [factor,stretch,Blocks.budget,Blocks.depth,show (16:ℕ) = 2^4 from rfl,
    ← pow_mul,← pow_add,← pow_add]

theorem local_counts (hw : Window n p k c) (hr : 0 < r) (hr' : r ≤ D)
    (h : Rep p × Fin D → Bin p (k*r)) :
    n*(D+1)+1+entries (materialize h)+repeats p * bins p (k*r) ≤ factor p * (n*D) ∧
    (D+1)+entries (materialize h)+repeats p * bins p (k*r)+2^lengthLog p (k*r)
      ≤ factor p * D := by
  have hn := hw.pop
  have hd := hr.trans_le hr'
  have hu : repeats p * bins p (k*r) ≤ 2^lengthLog p (k*r) :=
    Nat.le_pow_clog (by decide : 1 < 2) _
  have hx := (length_bound hw hr).trans (Nat.mul_le_mul_left _ hr')
  have he : entries (materialize h) ≤ stretch p * D := by
    rw [entries_eq]
    exact Nat.mul_le_mul_right _ (repeats_le p)
  have hl := (show 0 < stretch p by unfold stretch; positivity)
  have hD := Nat.le_mul_of_pos_left D hl
  have hnD := Nat.le_mul_of_pos_left (stretch p * D) hn
  have h₁ := Nat.le_mul_of_pos_right n hd
  have h₂ := Nat.mul_le_mul_left n hD
  have hh (X : ℕ) : 16*stretch p*X ≤ factor p * X :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pow_pos (Blocks.budget_pos p) _))
  constructor
  · apply le_trans _ (hh (n*D))
    rw [mul_assoc,mul_left_comm (stretch p) n D,Nat.mul_add,Nat.mul_one]
    omega
  · apply le_trans _ (hh D)
    rw [mul_assoc]
    omega

theorem recursive_count (hw : Window n p k c) (hr : 0 < r) {x : ℕ}
    (ha : 0 ≤ A)
    (h : (x:ℝ) ≤ A*(Blocks.budget p:ℝ)^Blocks.depth p * 2^lengthLog p (k*r)) :
    (x:ℝ) ≤ factor p * (A*r) := by
  have hh : (2:ℝ)^lengthLog p (k*r) ≤ stretch p * (r:ℝ) := by exact_mod_cast length_bound hw hr
  apply h.trans
  rw [factor]
  push_cast
  have hu := mul_nonneg ha (pow_nonneg (Nat.cast_nonneg (α := ℝ) (Blocks.budget p)) (Blocks.depth p))
  apply (mul_le_mul_of_nonneg_left hh hu).trans
  have he := mul_nonneg hu (mul_nonneg (Nat.cast_nonneg (α := ℝ) (stretch p))
    (Nat.cast_nonneg (α := ℝ) r))
  linarith only [he]

structure Counts (S : Store n D) (p : ℕ) (r : ℕ) (A B : ℝ) : Prop where
  space : (S.cells:ℝ) ≤ factor p * ((n:ℝ)*D + A*r)
  query (q : Fin D → Bool) : (S.ticks q:ℝ) ≤ factor p * ((D:ℝ) + B*r)

theorem build_counts (hw : Window n p k c) (P : Words n D)
    (hK : 0 < k*r) (hr : r ≤ D) (hD : D ≤ 2^((size p)^2))
    (hl : Leaves n p a g (reduced c (Sizes.scale n)) A B) :
    Counts (build p a g k r hw.pop hK P) p r A B := by
  let h := makeLabels p (k*r) hK P
  have hr' : 0 < r := Nat.pos_of_mul_pos_left hK
  have hs := sketch_fits hw hr' hr hD
  have ht := make_valid hl hs (enough hw.level hs) (fun i => sketch (materialize h) (P i))
  have hh := local_counts hw hr' hr h
  rw [build,readGrid_cache]
  constructor
  · rw [Store.cells,Nat.cast_add,mul_add (factor p:ℝ)]
    refine add_le_add ?_ (recursive_count hw hr' hl.space_nonneg ht.space)
    exact_mod_cast hh.1
  · intro q
    rw [Store.ticks,Nat.cast_add,mul_add (factor p:ℝ)]
    refine add_le_add ?_ (recursive_count hw hr' hl.query_nonneg (ht.query _))
    exact_mod_cast hh.2

theorem scan_counts (hn : 0 < n) (hd : 0 < D) :
    (Store.scan (n := n) (D := D)).cells ≤ 8*n*D ∧
    ∀ q : Fin D → Bool, (Store.scan (n := n)).ticks q ≤ 8*n*D := by
  have h₁ := Nat.le_mul_of_pos_right n hd
  have h₂ := Nat.le_mul_of_pos_left D hn
  constructor
  · rw [Store.cells,Nat.mul_add,Nat.mul_one,mul_assoc]
    omega
  · intro q
    rw [Store.ticks,Nat.mul_add,Nat.mul_one,Nat.add_mul,mul_assoc,mul_assoc]
    omega

end DetANN.Large
