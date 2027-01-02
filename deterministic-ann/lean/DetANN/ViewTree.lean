import DetANN.ViewCost

/-!
Compose the additive dimension reduction with the finite Hamming
guarantee at each leaf. C can include a margin below the approximation
parameter c used to build the leaves.
-/
noncomputable section
open DetANN.Rational
namespace DetANN.Blocks

variable {n p s k : ℕ} {a g : ℕ} {C A B : ℝ}

structure Leaves (n p : ℕ) (a g : ℕ) (C A B : ℝ) : Prop where
  pop : 0 < n
  max : n ≤ 2^size p
  level : 0 < p
  approximation : 0 ≤ C
  bounded : C ≤ size p
  data : (n:ℝ) ≤ A
  visits : 1 ≤ B
  leaf {s : ℕ} (hs : s ≤ 192*p) (P : Words n (2^s)) :
    Correct (assemble a g P) P C ∧
    (↑(n*(2^s+1)+(assemble a g P).tree.cells:ℕ):ℝ) ≤ A ∧
    ∀ q, ((assemble a g P).tree.ticks q:ℝ) ≤ B

theorem Leaves.space_nonneg (h : Leaves n p a g C A B) : 0 ≤ A :=
  (Nat.cast_nonneg n).trans h.data

theorem Leaves.query_nonneg (h : Leaves n p a g C A B) : 0 ≤ B := zero_le_one.trans h.visits

structure Valid (P : Words n (2^s)) (W : Wide n p s) (k : ℕ) (C A B : ℝ) : Prop where
  space : (W.cells:ℝ) ≤ A*(budget p:ℝ)^k*(2:ℝ)^s
  query (q : Fin (2^s) → Bool) : (W.ticks q:ℝ) ≤ B*(budget p:ℝ)^k*(2:ℝ)^s
  bound (f : Fin n) (q : Fin (2^s) → Bool) (x : Fin n) :
    (hamming (P (W.answer f q)) q:ℝ) ≤ C*hamming (P x) q + (loss p k:ℝ)*(2:ℝ)^s

theorem valid_leaf (h : Leaves n p a g C A B) (hs : s ≤ 192*p)
    (P : Words n (2^s)) (k : ℕ) :
    Valid P (Wide.leaf (p := p) P (assemble a g P)) k C A B := by
  obtain ⟨hc,ha,hb⟩ := h.leaf hs P
  have he {x : ℝ} (hx : 0 ≤ x) : x ≤ x*(budget p:ℝ)^k*2^s :=
    (le_mul_of_one_le_right hx (one_le_pow₀ (by exact_mod_cast budget_pos p))).trans
      (le_mul_of_one_le_right (mul_nonneg hx (pow_nonneg (Nat.cast_nonneg _) _))
        (one_le_pow₀ (by norm_num)))
  refine ⟨ha.trans (he h.space_nonneg),fun q => (hb q).trans (he h.query_nonneg),?_⟩
  intro f q x
  obtain ⟨i,hi,hh⟩ := hc q
  rw [Wide.answer,hi,Option.getD_some]
  exact (hh x).trans (le_add_of_nonneg_right
    (mul_nonneg (loss_nonneg _ _) (pow_nonneg zero_le_two _)))

theorem valid_layer (h : Leaves n p a g C A B) (hs : s ≤ limit p)
    (hl : 192*p < s) (P : Words n (2^s))
    (child : Slot p s → Wide n p (nextDim s))
    (hchild : ∀ i, Valid (sub (fun x => rows (P x)) (partition p (fun x => rows (P x))) i)
      (child i) k C A B) :
    Valid P (.layer (fun x => rows (P x)) (partition p (fun x => rows (P x))) child) (k+1)
      C A B := by
  let G := fun x => rows (P x)
  let v := partition p G
  constructor
  · rw [Wide.cells]
    apply combine_cost h.space_nonneg _ (fun i => (hchild i).space)
    have hh := Nat.cast_le (α := ℝ) |>.mpr (space_layer h.pop p s)
    rw [Nat.cast_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right h.data (Nat.cast_nonneg _))
  · intro q
    rw [Wide.ticks]
    apply combine_cost h.query_nonneg _ (fun i => (hchild i).query (restrict v i (rows q)))
    exact (Nat.cast_le.mpr (ticks_layer hs)).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) h.visits)
  · intro f q x
    let ans := fun i => (child i).answer f (restrict v i (rows q))
    have hb (i : Slot p s) (j : Fin n) :
        (price G v (rows q) i (ans i):ℝ) ≤ C*price G v (rows q) i j +
          (loss p k:ℝ)*Fintype.card (Row s) := by
      rw [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
      exact (hchild i).bound f _ j
    letI : Nonempty (Fin n) := ⟨f⟩
    have hu := combine_bound G v (rows q) (partition_score p G)
      (adequate h.level h.pop h.max hs hl) h.approximation
      (productList (batches p) (width s)) (productList_finset _ _) (productList_unique _ _)
      (height p s) (by rw [productList,List.length_ofFn,arity]) f ans hb x
    have hd : (Fintype.card (Row s):ℝ)*Fintype.card (Col s) = (2:ℝ)^s := by
      rw [Fintype.card_fin,Fintype.card_fin]
      exact_mod_cast dimension s
    rw [hd] at hu
    unfold G at hu
    rw [rows_dist,rows_dist] at hu
    rw [Wide.answer]
    simp only [cache_eq]
    exact hu.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (loss_step h.bounded hs k) (pow_nonneg zero_le_two _)) _)

theorem make_valid (h : Leaves n p a g C A B) (hs : s ≤ limit p) (he : Enough p s k)
    (P : Words n (2^s)) : Valid P (make p a g k P) k C A B := by
  induction k generalizing s with
  | zero =>
    rw [make]
    exact valid_leaf h he.done P _
  | succ k ih =>
    rw [make]
    split
    next ht => exact valid_leaf h ht P _
    next ht =>
      simp only [cachePair_eq,readGrid_cache,cache_eq]
      apply valid_layer h hs (lt_of_not_ge ht)
      intro i
      exact ih ((Nat.sub_le s _).trans hs) (he.step h.level (lt_of_not_ge ht)) _

end DetANN.Blocks
