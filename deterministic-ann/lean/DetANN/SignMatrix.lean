import DetANN.Independent

/-!
Sign matrices, their bilinear moments and a fourth-order coordinate
expansion of the squared norm error.
-/
noncomputable section
open Real Finset
open scoped Classical
namespace DetANN

abbrev Mat (K ι : Type*) := K → ι → Bool
abbrev Pair (ι : Type*) := ι × ι
abbrev Four (ι : Type*) := Pair (Pair ι)

variable {ι K : Type*} [Fintype ι] [Fintype K] [DecidableEq ι] [DecidableEq K]

def project (A : Mat K ι) (x : Vec ι) : Vec K :=
  fun i => ip (signs (A i)) x / √(Fintype.card K : ℝ)

def rowValue (x y : Vec ι) (s : ι → Bool) := ip (signs s) x * ip (signs s) y

def entry (p : Pair ι) (s : ι → Bool) := bitSign (s p.1) * bitSign (s p.2)

def tens (x y : Vec ι) : Vec (Pair ι) := fun p => x p.1 * y p.2

def cell (A : Mat K ι) (p : Pair ι) := empirical (entry p) A - mean (entry p)

def quadCell (p : Four ι) (A : Mat K ι) := cell A p.1 * cell A p.2

def fourth (x : Vec ι) : Vec (Four ι) := tens (tens x x) (tens x x)

def sqErr (x : Vec ι) (A : Mat K ι) := sqn (project A x) - sqn x

def rowCost (p : ℕ) : ℝ := 4 * momentC * p * (momentC * (2*p))^2

omit [DecidableEq ι] [DecidableEq K] in
theorem project_sub (A : Mat K ι) (x y : Vec ι) :
    project A (x-y) = project A x - project A y := by
  funext i
  simp [project, ip_sub_right, sub_div]

omit [DecidableEq ι] [DecidableEq K] in
theorem project_smul (A : Mat K ι) (r : ℝ) (x : Vec ι) :
    project A (r • x) = r • project A x := by
  funext i
  simp [project, ip_smul_right, mul_div_assoc]

omit [DecidableEq ι] [DecidableEq K] in
theorem ip_project (A : Mat K ι) (x y : Vec ι) :
    ip (project A x) (project A y) = empirical (rowValue x y) A := by
  rw [ip, empirical, mean]
  simp only [project, rowValue, div_mul_div_comm, ← sq, sq_sqrt (Nat.cast_nonneg _)]
  simp only [div_eq_mul_inv, ← sum_mul]

theorem entry_mean (i j : ι) :
    mean (entry (i,j)) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    unfold entry
    simp [← sq, bitSign_sq]
  · rw [if_neg h]
    exact (mean_pi_pair h bitSign bitSign).trans (by simp)

omit [DecidableEq ι] in
theorem row_expand (x y : Vec ι) (s : ι → Bool) :
    rowValue x y s = ∑ p, tens x y p * entry p s := by
  rw [rowValue, ip, ip, Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [tens, entry, signs]
  ring

theorem row_mean (x y : Vec ι) : mean (rowValue x y) = ip x y := by
  calc
    _ = mean (fun s => ∑ p, tens x y p * entry p s) := mean_congr (row_expand x y)
    _ = ∑ p, tens x y p * mean (entry p) := by
      rw [mean_sum]
      exact sum_congr rfl fun _ _ => mean_scale _ _
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [entry_mean, tens, ip]

theorem projection_moment [Nonempty K] {p : ℕ} (hp : 0 < p) {x y : Vec ι}
    (hx : sqn x = 1) (hy : sqn y = 1) :
    mean (fun A : Mat K ι =>
      (ip (project A x) (project A y) - ip x y)^(2*p)) ≤
      (rowCost p / Fintype.card K)^p := by
  have h := sample_moment (K := K) (rowValue x y) hp
  rw [row_mean] at h
  simp only [ip_project]
  apply h.trans
  have hc := momentC_pos
  refine (mul_le_mul_of_nonneg_left (product_moment hp hx hy) (by positivity)).trans_eq ?_
  rw [pow_mul _ 2 p, ← mul_pow]
  congr 1
  unfold rowCost
  ring

theorem projection_second [Nonempty K] {x : Vec ι} (hx : sqn x = 1) :
    mean (fun A : Mat K ι => sqErr x A ^ 2) ≤ rowCost 1 / Fintype.card K := by
  simpa only [pow_one] using projection_moment (K := K) (p := 1) (by decide) hx hx

omit [DecidableEq ι] [DecidableEq K] in
theorem tens_norm (x y : Vec ι) : sqn (tens x y) = sqn x * sqn y := by
  rw [sqn_eq, sqn_eq, sqn_eq, Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun j _ => mul_pow _ _ _

omit [DecidableEq ι] in
theorem fourth_norm {x : Vec ι} (hx : sqn x = 1) : sqn (fourth x) = 1 := by
  simp [fourth, tens_norm, hx]

omit [DecidableEq K] in
theorem err_expand (A : Mat K ι) (x : Vec ι) :
    sqErr x A = ∑ p, tens x x p * cell A p := by
  have hrow : rowValue x x = fun s => ∑ p, tens x x p * entry p s :=
    funext (row_expand x x)
  change ip (project A x) (project A x) - ip x x = _
  rw [ip_project, ← row_mean, hrow]
  unfold cell empirical
  simp only [mean_sum, mean_scale, mul_sub, sum_sub_distrib]

omit [DecidableEq K] in
theorem square_expand (A : Mat K ι) (x : Vec ι) :
    sqErr x A ^ 2 = ∑ p, fourth x p * quadCell p A := by
  conv_rhs => rw [Fintype.sum_prod_type]
  rw [err_expand, sq, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  change _ = (tens x x i * tens x x j) * (cell A i * cell A j)
  ring

omit [DecidableEq K] in
theorem cell_abs [Nonempty K] (A : Mat K ι) (p : Pair ι) : |cell A p| ≤ 1 := by
  rcases p with ⟨i,j⟩
  by_cases h : i = j
  · subst j
    rw [cell, entry_mean]
    simp [empirical, entry, ← sq, bitSign_sq]
  · have hb (l : K) : -1 ≤ entry (i,j) (A l) ∧ entry (i,j) (A l) ≤ 1 := by
      cases hi : A l i <;> cases hj : A l j <;> norm_num [entry, bitSign, hi, hj]
    rw [cell, entry_mean, if_neg h, sub_zero, abs_le]
    exact ⟨(mean_const (Ω := K) (-1)).symm.trans_le (mean_mono fun l => (hb l).1),
      (mean_mono fun l => (hb l).2).trans_eq (mean_const _)⟩

omit [DecidableEq K] in
theorem quad_sq [Nonempty K] (p : Four ι) (A : Mat K ι) :
    quadCell p A ^ 2 ≤ 1 := by
  have h : |quadCell p A| ≤ 1 := by
    rw [quadCell, abs_mul]
    exact (mul_le_mul (cell_abs _ _) (cell_abs _ _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  nlinarith [sq_abs (quadCell p A), abs_nonneg (quadCell p A)]

end DetANN
