import DetANN.Finite
import Mathlib.Data.Real.Sqrt

/-!
Coordinate vectors over an arbitrary finite coordinate type. Normalization is
total. We require positive squared norm wherever a unit vector is needed.
-/

noncomputable section
open Finset

namespace DetANN

abbrev Vec (ι : Type*) := ι → ℝ

variable {ι J : Type*} [Fintype ι]

def ip (x y : Vec ι) : ℝ := ∑ i, x i * y i
def sqn (x : Vec ι) : ℝ := ip x x
def unit (x : Vec ι) : Vec ι := (Real.sqrt (sqn x))⁻¹ • x

theorem ip_comm (x y : Vec ι) : ip x y = ip y x := by simp [ip, mul_comm]

@[simp] theorem ip_zero (x : Vec ι) : ip x 0 = 0 := by simp [ip]
@[simp] theorem zero_ip (y : Vec ι) : ip 0 y = 0 := by simp [ip]

theorem ip_add_left (x y z : Vec ι) : ip (x + y) z = ip x z + ip y z := by
  simp [ip, add_mul, sum_add_distrib]

theorem ip_sub_left (x y z : Vec ι) : ip (x - y) z = ip x z - ip y z := by
  simp [ip, sub_mul, sum_sub_distrib]

theorem ip_add_right (x y z : Vec ι) : ip x (y + z) = ip x y + ip x z := by
  simp [ip, mul_add, sum_add_distrib]

theorem ip_sub_right (x y z : Vec ι) : ip x (y - z) = ip x y - ip x z := by
  simp [ip, mul_sub, sum_sub_distrib]

theorem ip_smul_left (r : ℝ) (x y : Vec ι) :
    ip (r • x) y = r * ip x y := by simp [ip, mul_assoc, mul_sum]

theorem ip_smul_right (r : ℝ) (x y : Vec ι) :
    ip x (r • y) = r * ip x y := by
  rw [ip_comm, ip_smul_left, ip_comm]

theorem ip_sum_left (s : Finset J) (f : J → Vec ι) (x : Vec ι) :
    ip (∑ j ∈ s, f j) x = ∑ j ∈ s, ip (f j) x := by
  simp only [ip, sum_apply, sum_mul]
  rw [sum_comm]

theorem ip_sum_right (s : Finset J) (f : J → Vec ι) (x : Vec ι) :
    ip x (∑ j ∈ s, f j) = ∑ j ∈ s, ip x (f j) := by
  rw [ip_comm, ip_sum_left]
  exact sum_congr rfl fun _ _ => ip_comm _ _

theorem sqn_sum (s : Finset J) (f : J → Vec ι) :
    sqn (∑ i ∈ s, f i) = ∑ i ∈ s, ∑ j ∈ s, ip (f i) (f j) := by
  rw [sqn, ip_sum_left]
  exact sum_congr rfl fun _ _ => ip_sum_right _ _ _

theorem sqn_eq (x : Vec ι) : sqn x = ∑ i, x i ^ 2 := by simp [sqn, ip, sq]

theorem sqn_nonneg (x : Vec ι) : 0 ≤ sqn x := by
  rw [sqn_eq]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem sqn_zero_iff (x : Vec ι) : sqn x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have le : x i ^ 2 ≤ sqn x := by
      rw [sqn_eq]
      exact single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    simp only [Pi.zero_apply]
    nlinarith
  · rintro rfl
    simp [sqn]

theorem sqn_pos {x : Vec ι} (hx : x ≠ 0) : 0 < sqn x :=
  lt_of_le_of_ne (sqn_nonneg _) (Ne.symm (mt (sqn_zero_iff x).mp hx))

theorem ip_self (x : Vec ι) : ip x x = sqn x := rfl

theorem sqn_smul (t : ℝ) (x : Vec ι) :
    sqn (t • x) = t ^ 2 * sqn x := by
  rw [sqn, ip_smul_left, ip_smul_right, ip_self]
  ring

theorem sqn_add (x y : Vec ι) : sqn (x + y) = sqn x + 2 * ip x y + sqn y := by
  rw [sqn, ip_add_left, ip_add_right, ip_add_right, ip_comm y x, ip_self, ip_self]
  ring

theorem sqn_sub (x y : Vec ι) : sqn (x - y) = sqn x - 2 * ip x y + sqn y := by
  rw [sqn, ip_sub_left, ip_sub_right, ip_sub_right, ip_comm y x, ip_self, ip_self]
  ring

theorem sqn_unit {x : Vec ι} (hx : 0 < sqn x) : sqn (unit x) = 1 := by
  rw [unit, sqn_smul, inv_pow, Real.sq_sqrt hx.le, inv_mul_cancel₀ hx.ne']

theorem ip_unit (x y : Vec ι) :
    ip (unit x) (unit y) = ip x y / (Real.sqrt (sqn x) * Real.sqrt (sqn y)) := by
  rw [unit, unit, ip_smul_left, ip_smul_right, div_eq_mul_inv, mul_inv_rev]
  ring

theorem ip_sq_le (x y : Vec ι) : ip x y ^ 2 ≤ sqn x * sqn y := by
  rw [sqn_eq, sqn_eq]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem abs_ip_le_one {x y : Vec ι} (hx : sqn x = 1) (hy : sqn y = 1) :
    |ip x y| ≤ 1 := by
  have hc := ip_sq_le x y
  rw [hx, hy] at hc
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem sum_fourth_le (x : Vec ι) :
    ∑ i, x i ^ 4 ≤ sqn x ^ 2 := by
  have aux (i : ι) : x i ^ 2 ≤ sqn x := by
    rw [sqn_eq]
    exact single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  calc
    _ ≤ ∑ i, x i ^ 2 * sqn x := by
      apply sum_le_sum
      intro i _
      rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
      exact mul_le_mul_of_nonneg_left (aux i) (sq_nonneg _)
    _ = _ := by rw [← sum_mul, ← sqn_eq, sq]

/-- Boolean words map to a unit grid, with the squared metric exactly Hamming. -/
def embed (x : ι → Bool) : Vec ι := fun i => if x i then 1 else 0
def hamming (x y : ι → Bool) : ℕ := ∑ i, if x i = y i then 0 else 1

theorem hamming_eq_sqn (x y : ι → Bool) :
    (hamming x y : ℝ) = sqn (embed x - embed y) := by
  rw [hamming, Nat.cast_sum, sqn_eq]
  apply sum_congr rfl
  intro i _
  cases hx : x i <;> cases hy : y i <;> norm_num [embed, hx, hy]

theorem boolean_sphere (x : ι → Bool) :
    sqn (embed x - fun _ => 1/2) = (Fintype.card ι : ℝ) / 4 := by
  rw [sqn_eq]
  calc
    _ = ∑ _ : ι, (1/4:ℝ) := by
      apply sum_congr rfl
      intro i _
      cases hx : x i <;> norm_num [embed, hx]
    _ = _ := by simp [div_eq_mul_inv]

end DetANN
