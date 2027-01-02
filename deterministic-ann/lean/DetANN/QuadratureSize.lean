import DetANN.SignOrder
import DetANN.Overhead

/-!
The number of possible signs is much larger than the local envelope
after exponentiation. The low-order recursion needs at most Z calls
to the projection objective, even using one list across all maps.
-/
noncomputable section
namespace DetANN.Sizes

variable {t D : ℕ}

theorem bit_count (hd : D ≤ high t) :
    2*(maps t * (b t * D))+1 ≤ base t^(t+3) := by
  have hh : high t ≤ base t := by unfold base; omega
  have hb : b t ≤ base t := by unfold base; omega
  have hm : maps t ≤ base t^t := by
    unfold maps
    rw [sq,pow_mul]
    exact Nat.pow_le_pow_left hh _
  have hp : 3 ≤ base t := by
    have h : 0 < high t := by unfold high; positivity
    unfold base
    omega
  have hpos : 1 ≤ base t ^ (t+2) := Nat.succ_le_of_lt (by positivity)
  have he : maps t * (b t * D) ≤ base t^(t+2) := by
    rw [pow_add,sq]
    exact Nat.mul_le_mul hm (Nat.mul_le_mul hb (hd.trans hh))
  calc
    _ ≤ base t^(t+2)*3 := by omega
    _ ≤ _ := by rw [pow_succ _ (t+2)]; gcongr

theorem bit_order (ht : 0 < t) : (t+3)*signOrder (h t) ≤ order t := by
  have he : signOrder (h t) ≤ 8*t^4 := by
    have hh : 1 ≤ t^4 := Nat.succ_le_of_lt (by positivity)
    unfold h signOrder
    exact max_le (by omega) (by omega)
  calc
    _ ≤ (4*t)*(8*t^4) := Nat.mul_le_mul (by omega) he
    _ = 32*t^5 := by ring
    _ ≤ 1024*t^12 := by gcongr <;> omega
    _ ≤ order t := by unfold order; omega

theorem quadrature_cost (a γ : ℝ) (ht : 0 < t) (hd : D ≤ high t) :
    leaves (maps t * (b t * D)) (signOrder (h t)) ≤ localSize a γ t := by
  apply (leaves_bound _ _).trans
  apply (Nat.pow_le_pow_left (bit_count hd) _).trans
  rw [← pow_mul]
  apply (Nat.pow_le_pow_right (show 0 < base t from by unfold base; omega) (bit_order ht)).trans
  unfold localSize
  generalize 2^(b t*t^64) = z
  omega

end DetANN.Sizes
