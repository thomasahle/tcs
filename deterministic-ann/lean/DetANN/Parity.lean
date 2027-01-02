import DetANN.ProductTest

/-!
The bit in a bucket is the parity of the selected coordinates.
Products of ±1 implement parity. Storing the preimages of the buckets
lets the query read each input bit just once per repetition.
-/
open Finset
namespace DetANN.Parity

variable {I B T : Type*} [Fintype I] [Fintype B] [DecidableEq B]

def negBit (x : Bool) : ℚ := if x then -1 else 1

def bucket (h : I → B) (b : B) : Finset I := univ.filter (fun i => h i = b)

def bit (s : Finset I) (x : I → Bool) : Bool :=
  decide (∏ i ∈ s, negBit (x i) = -1)

def encode (h : I → B) (x : I → Bool) : B → Bool := fun b => bit (bucket h b) x

noncomputable section

def diff (x y : Bool) : ℝ := if x = y then 0 else 1

theorem diff_mem (x y : Bool) : diff x y = 0 ∨ diff x y = 1 := by unfold diff; split <;> simp
theorem diff_nonneg (x y : Bool) : 0 ≤ diff x y := by unfold diff; split <;> norm_num
theorem diff_le (x y : Bool) : diff x y ≤ 1 := by unfold diff; split <;> norm_num

omit [Fintype I] in
theorem sign_bit (s : Finset I) (x : I → Bool) :
    negBit (bit s x) = ∏ i ∈ s, negBit (x i) := by
  classical
  have he : (∏ i ∈ s, negBit (x i)) = -1 ∨ (∏ i ∈ s, negBit (x i)) = 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [prod_insert hi]
      rcases ih with h|h <;> rw [h] <;> cases hx : x i <;> norm_num [negBit]
  unfold bit
  rcases he with h|h <;> rw [h] <;> norm_num [negBit]

theorem sign_diff (x y : Bool) : (negBit x:ℝ)*(negBit y:ℝ) = 1 - 2*diff x y := by
  cases x <;> cases y <;> norm_num [negBit,diff]

theorem dist_eq (x y : I → Bool) :
    (hamming x y:ℝ) = ∑ i, diff (x i) (y i) := by
  rw [hamming,Nat.cast_sum]
  exact sum_congr rfl fun i _ => by unfold diff; split <;> simp

theorem dist_card (x y : I → Bool) :
    hamming x y = (univ.filter fun i => x i ≠ y i).card := by
  simp only [hamming,card_filter,Ne,ite_not]

theorem dist_comm (x y : I → Bool) : hamming x y = hamming y x := by simp [hamming,eq_comm]

theorem dist_three (x y q : I → Bool) :
    (hamming y q:ℝ) = hamming x y + (hamming x q:ℝ) -
      2 * ∑ i, diff (x i) (y i)*diff (x i) (q i) := by
  rw [dist_eq,dist_eq,dist_eq,← sum_add_distrib,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases hx : x i <;> cases hy : y i <;> cases hq : q i <;> norm_num [diff]

theorem dist_triangle (x y q : I → Bool) :
    (hamming x y:ℝ) ≤ hamming y q + (hamming x q:ℝ) := by
  rw [dist_eq,dist_eq,dist_eq,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  cases hx : x i <;> cases hy : y i <;> cases hq : q i <;> norm_num [diff]

omit [Fintype I] in
theorem bit_le (s : Finset I) (x q : I → Bool) :
    diff (bit s x) (bit s q) ≤ ∑ i ∈ s, diff (x i) (q i) := by
  by_cases h : ∀ i ∈ s, x i = q i
  · have he : bit s x = bit s q := by
      unfold bit
      rw [prod_congr (s₁ := s) (s₂ := s) rfl
        (show ∀ i ∈ s, negBit (x i) = negBit (q i) from fun i hi => congrArg negBit (h i hi))]
    rw [he,diff,if_pos rfl]
    exact sum_nonneg fun _ _ => diff_nonneg _ _
  push Not at h
  obtain ⟨i,hi,hx⟩ := h
  have hh := single_le_sum (f := fun i => diff (x i) (q i)) (fun _ _ => diff_nonneg _ _) hi
  change diff (x i) (q i) ≤ _ at hh
  rw [diff,if_neg hx] at hh
  exact (diff_le _ _).trans hh

theorem bucket_sum (h : I → B) (f : B → ℝ) (g : I → ℝ) :
    ∑ b, f b * ∑ i ∈ bucket h b, g i = ∑ i, f (h i)*g i := by
  simp only [bucket,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  simp

theorem bucket_count (h : I → B) : ∑ b, (bucket h b).card = Fintype.card I := by
  simp only [bucket,card_filter]
  rw [sum_comm]
  simp

theorem encode_test (h : I → B) (f : B → ℝ) (hf : ∀ b, 0 ≤ f b) (x q : I → Bool) :
    ∑ b, f b * diff (encode h x b) (encode h q b) ≤ ∑ i, f (h i)*diff (x i) (q i) := by
  rw [← bucket_sum h f (fun i => diff (x i) (q i))]
  exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (bit_le _ _ _) (hf b)

theorem contract (h : I → B) (x y : I → Bool) :
    (hamming (encode h x) (encode h y):ℝ) ≤ hamming x y := by
  rw [dist_eq,dist_eq]
  simpa only [one_mul] using encode_test h (fun _ => 1) (fun _ => zero_le_one) x y

end
end DetANN.Parity
