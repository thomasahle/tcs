import DetANN.Views

/-!
The total dimension of a batch equals the input dimension. A single
factor polynomial in N per stage covers the stored and visited cells.
All levels together have logarithmic overhead O((log N)^2).
-/
open DetANN.Rational
namespace DetANN.Blocks

variable {n p s k : ℕ}

def allowance (p s : ℕ) := 1024 * batches p * (size p)^2 * 2^s

theorem space_layer (hn : 0 < n) (p s : ℕ) :
    n*(2^s+1) + 2^nextDim s*batches p + 1 + batches p * width s ≤ n * allowance p s := by
  have hd : 0 < 2^s := Nat.two_pow_pos _
  have hb : 0 < 2^nextDim s := Nat.two_pow_pos _
  have hm := width_pos s
  have ht := batches_pos p
  have hp := size_pos p
  let L := n * batches p * (size p)^2 * 2^s
  have h₁ : n * 2^s ≤ L := by
    unfold L
    exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_right _ ht).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))
  have h₂ : batches p * 2^s ≤ L := by
    unfold L
    exact Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ hn).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))
  have h₃ : 2^nextDim s*batches p ≤ L := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (show 2^nextDim s ≤ 2^s from
      Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))).trans h₂
  have h₄ : batches p * width s ≤ L := by
    exact (Nat.mul_le_mul_left _ (show width s ≤ 2^s by
      rw [← dimension s]; exact Nat.le_mul_of_pos_left _ hb)).trans h₂
  have hl : n * allowance p s = 1024*L := by unfold L allowance; ring
  have h₅ := Nat.le_mul_of_pos_right n hd
  rw [hl,Nat.mul_add,Nat.mul_one]
  omega

theorem ticks_layer (hs : s ≤ limit p) :
    let l := productList (batches p) (width s)
    (l.length + votes (height p s) l) * (4*(2^nextDim s+1)) ≤ allowance p s := by
  intro l
  have hl : l.length = batches p * width s := List.length_ofFn
  have hh : 1+height p s ≤ 33*(size p)^2 := by
    have := height_le hs
    have hp : 0 < size p ^ 2 := pow_pos (size_pos p) _
    omega
  have h₁ : 2^nextDim s + 1 ≤ 2*2^nextDim s := by have := Nat.two_pow_pos (nextDim s); omega
  rw [votes_eq,hl,← one_add_mul]
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ hh) (Nat.mul_le_mul_left _ h₁))
  unfold allowance
  rw [← dimension s]
  ring_nf
  gcongr
  norm_num

theorem combine_cost {A : ℝ} (ha : 0 ≤ A) (C : Slot p s → ℕ)
    (hC : ∀ i, (C i:ℝ) ≤ A*(budget p:ℝ)^k*(2:ℝ)^nextDim s)
    {l : ℕ} (hl : (l:ℝ) ≤ A*allowance p s) :
    (↑(l + ∑ j, C j : ℕ):ℝ) ≤ A*(budget p:ℝ)^(k+1)*(2:ℝ)^s := by
  have hb : (1:ℝ) ≤ budget p := by exact_mod_cast budget_pos p
  have hd : (2:ℝ)^nextDim s * width s = (2:ℝ)^s := by exact_mod_cast dimension s
  have ht : 2*(batches p:ℝ) ≤ budget p := by
    have h₁ : (1:ℝ) ≤ (size p:ℝ)^2 := one_le_pow₀ (by exact_mod_cast size_pos p)
    rw [budget_eq]
    push_cast
    linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) (batches p)),
      Nat.cast_nonneg (α := ℝ) (batches p)]
  have he : (allowance p s:ℝ) = budget p * (2:ℝ)^s / 2 := by
    unfold allowance
    rw [budget_eq]
    push_cast
    ring
  have h₁ : A*allowance p s ≤ A*(budget p:ℝ)^(k+1)*2^s / 2 := by
    rw [he,pow_succ]
    have hh := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := k) hb)
      (mul_nonneg (mul_nonneg ha (Nat.cast_nonneg (budget p))) (pow_nonneg zero_le_two s))
    linarith only [hh]
  have h₂ : ∑ i, (C i:ℝ) ≤ A*(budget p:ℝ)^(k+1)*2^s / 2 := by
    apply le_trans (Finset.sum_le_sum (s := Finset.univ) fun i _ => hC i)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Slot,Batch,Col,
      Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    rw [pow_succ,← hd]
    have hh := mul_le_mul_of_nonneg_right ht (mul_nonneg (mul_nonneg
      (mul_nonneg ha (pow_nonneg (Nat.cast_nonneg (budget p)) k))
      (pow_nonneg zero_le_two (nextDim s))) (Nat.cast_nonneg (width s)))
    linarith only [hh]
  rw [Nat.cast_add,Nat.cast_sum]
  linarith only [hl,h₁,h₂]

end DetANN.Blocks
