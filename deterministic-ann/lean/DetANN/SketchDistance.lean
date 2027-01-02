import DetANN.SketchAverages

/-!
For a near point x and any competitor y, let E be the query errors
from x and F the coordinates on which x,y differ. An odd bucket of
both supports contains some coordinate of E mapped to an odd bucket
of F. A test for each individual coordinate suffices for every E.
-/
noncomputable section
open Finset
namespace DetANN.Parity

variable {T I B X : Type*} [Fintype I] [Fintype T] [Fintype B] [DecidableEq B]
variable {P : X → I → Bool} {h : T × I → B} {ε C c e : ℝ} {K k r : ℕ}

def overlap (h : T × I → B) (x y q : I → Bool) : ℝ :=
  ∑ t, ∑ b, diff (encode (family h t) x b) (encode (family h t) y b) *
    diff (encode (family h t) x b) (encode (family h t) q b)

theorem overlap_le (h : T × I → B) (x y q : I → Bool) :
    overlap h x y q ≤ ∑ i, touch h x y i * diff (x i) (q i) := by
  simp only [touch,sum_mul]
  rw [sum_comm]
  exact sum_le_sum fun t _ => encode_test (family h t) (fun b =>
    diff (encode (family h t) x b) (encode (family h t) y b)) (fun b => diff_nonneg _ _) x q

theorem total_le (h : T × I → B) (x q : I → Bool) :
    total h x q ≤ Fintype.card T * (hamming x q:ℝ) := by
  simpa only [total,sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := univ) (fun t _ => contract (family h t) x q)

theorem total_three (h : T × I → B) (x y q : I → Bool) :
    total h y q = total h x y + total h x q - 2*overlap h x y q := by
  unfold total overlap
  rw [← sum_add_distrib,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun t _ => dist_three _ _ _

structure Protected (P : X → I → Bool) (h : T × I → B) (K : ℕ) (ε : ℝ) : Prop where
  lower (x y : X) : Fintype.card T * ((min (hamming (P x) (P y)) K:ℝ) - ε*K) ≤
    total h (P x) (P y)
  outside (x y : X) (hle : hamming (P x) (P y) ≤ K) (i : I) (hi : P x i = P y i) :
    touch h (P x) (P y) i ≤ Fintype.card T * ε

theorem Protected.overlap_bound (hs : Protected P h K ε) (he : 0 ≤ ε)
    (x y : X) (hle : hamming (P x) (P y) ≤ K) (q : I → Bool) :
    overlap h (P x) (P y) q ≤ Fintype.card T *
      ((∑ i, diff (P x i) (P y i) * diff (P x i) (q i)) + ε*hamming (P x) q) := by
  have hh (i : I) : touch h (P x) (P y) i ≤ Fintype.card T * (diff (P x i) (P y i) + ε) := by
    by_cases hi : P x i = P y i
    · simpa [diff,hi] using hs.outside x y hle i hi
    have hu : touch h (P x) (P y) i ≤ ∑ _ : T, (1:ℝ) := sum_le_sum fun _ _ => diff_le _ _
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one] at hu
    rw [diff,if_neg hi]
    exact hu.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right he))
  apply (overlap_le _ _ _ _).trans
  rw [dist_eq,mul_sum,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  rw [← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hh i) (diff_nonneg _ _)

theorem Protected.shift_bound (hs : Protected P h K ε) (he : 0 ≤ ε)
    (x y : X) (hle : hamming (P x) (P y) ≤ K) (q : I → Bool) :
    Fintype.card T * ((hamming (P y) q:ℝ)-ε*K-2*ε*hamming (P x) q) +
      (total h (P x) q - Fintype.card T * (hamming (P x) q:ℝ)) ≤ total h (P y) q := by
  have hl := hs.lower x y
  rw [min_eq_left (by exact_mod_cast hle)] at hl
  have hh := hs.overlap_bound he x y hle q
  rw [dist_three (P x),total_three h (P x) (P y) q]
  linarith

theorem total_triangle (h : T × I → B) (x y q : I → Bool) :
    total h x y ≤ total h y q + total h x q := by
  unfold total
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => dist_triangle _ _ _

/-- One approximate nearest neighbour in the sketch suffices. The common
shift is nonpositive, so no search over shifted thresholds is needed. -/
theorem Protected.promised [Nonempty T] (hs : Protected P h (k*r) ε)
    (he : 0 ≤ ε) (hc : 1 ≤ C) (hk : c+2 ≤ k) (hm : C + e + ε*(k+2) ≤ c)
    (hr : 0 < r) (q : I → Bool) (x y : X) (hn : (hamming (P x) q:ℝ) ≤ r)
    (ha : total h (P y) q ≤ C*total h (P x) q + e*Fintype.card T*r) :
    (hamming (P y) q:ℝ) ≤ c*r := by
  let t := (Fintype.card T:ℝ)
  have ht : 0 < t := by unfold t; exact_mod_cast Fintype.card_pos
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hb := mul_le_mul_of_nonneg_right hm (mul_pos ht hr').le
  have hu := total_le h (P x) q
  have hx := mul_le_mul_of_nonneg_left hn ht.le
  have hl := mul_le_mul_of_nonneg_left (hu.trans hx) (show 0 ≤ C by linarith)
  have hv := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hc)
  rcases le_total (hamming (P x) (P y)) (k*r) with hh|hh
  · have hs' := hs.shift_bound he x y hh q
    rw [Nat.cast_mul] at hs'
    apply le_of_mul_le_mul_left _ ht
    have hf := mul_le_mul_of_nonneg_left hx he
    have hg := mul_le_mul_of_nonneg_left hx (show 0 ≤ C by linarith)
    unfold t at *
    linarith
  · have hK := hs.lower x y
    rw [min_eq_right (by exact_mod_cast hh),Nat.cast_mul] at hK
    have hp := total_triangle h (P x) (P y) q
    have hk' := mul_le_mul_of_nonneg_right hk (mul_pos ht hr').le
    have hε := mul_nonneg he (mul_pos ht hr').le
    have hpos := mul_pos ht hr'
    unfold t at *
    exfalso
    linarith

end DetANN.Parity
