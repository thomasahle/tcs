import DetANN.SketchScale

/-!
Pack the parity rows in a flat Boolean array, padding to a power of two.
The hash function is discarded. Store each label's preimage, so every
replicate reads D coordinates, including when many buckets are empty.
-/
open Finset DetANN.Blocks
namespace DetANN.Parity

variable {m n p D K : ℕ}

def pad (x : Fin m → Bool) (i : Fin (2^Nat.clog 2 m)) : Bool :=
  if h : i.val < m then x ⟨i.val,h⟩ else false

theorem pad_dist (x y : Fin m → Bool) : hamming (pad x) (pad y) = hamming x y := by
  rw [dist_card,dist_card]
  symm
  let f (i : Fin m) : Fin (2^Nat.clog 2 m) :=
    ⟨i.val,i.isLt.trans_le (Nat.le_pow_clog (by decide : 1 < 2) m)⟩
  apply card_bij (fun i _ => f i)
  · intro i hi
    have hh := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,by simpa only [pad,f,dif_pos i.isLt] using hh⟩
  · intro i _ j _ he
    have h := congrArg Fin.val he
    exact Fin.ext h
  · intro i hi
    have hh := (mem_filter.mp hi).2
    by_cases h : i.val < m
    · exact ⟨⟨i.val,h⟩,mem_filter.mpr ⟨mem_univ _,by simpa [pad,h] using hh⟩,rfl⟩
    · simp [pad,h] at hh

def flatten (x : Fin m × Fin n → Bool) : Fin (m*n) → Bool :=
  fun i => x (finProdFinEquiv.symm i)

theorem flatten_dist (x y : Fin m × Fin n → Bool) :
    hamming (flatten x) (flatten y) = hamming x y :=
  Equiv.sum_comp finProdFinEquiv.symm (fun i => if x i = y i then 0 else 1)

def lengthLog (p K : ℕ) := Nat.clog 2 (repeats p * bins p K)

abbrev Parts (D p K : ℕ) := PairTable (repeats p) (bins p K) (Finset (Fin D))

def materialize (h : Rep p × Fin D → Bin p K) : Parts D p K :=
  cachePair fun a => bucket (family h a.1) a.2

def sketch (A : Parts D p K) (x : Fin D → Bool) : Table (2^lengthLog p K) Bool :=
  cache (pad (flatten (fun a => bit (A a) x)))

def entries (A : Parts D p K) := ∑ a, (A a).card

theorem entries_eq (h : Rep p × Fin D → Bin p K) :
    entries (materialize h) = repeats p * D := by
  rw [entries,materialize,cachePair_eq,Fintype.sum_prod_type]
  simp [bucket_count,Rep]

theorem sketch_dist (h : Rep p × Fin D → Bin p K) (x y : Fin D → Bool) :
    (hamming (sketch (materialize h) x) (sketch (materialize h) y):ℝ) = total h x y := by
  simp only [sketch,cache_eq,materialize,cachePair_eq]
  erw [pad_dist,flatten_dist]
  rw [hamming,Fintype.sum_prod_type,Nat.cast_sum]
  rfl

theorem pad_le (hm : 0 < m) : 2^Nat.clog 2 m ≤ 2*m := by
  by_cases hh : 1 < m
  · have hl := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hh
    apply (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show Nat.clog 2 m ≤ (Nat.clog 2 m).pred+1 by rw [Nat.pred_eq_sub_one]; omega)).trans
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ hl.le
  · have he : m = 1 := by omega
    simp [he]

theorem padded_bound (p : ℕ) (hK : 0 < K) :
    2^lengthLog p K ≤ 2*(repeats p * bins p K) :=
  pad_le (Nat.mul_pos (repeats_pos p) (bins_pos p hK))

end DetANN.Parity
