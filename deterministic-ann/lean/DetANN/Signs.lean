import DetANN.Vectors
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
A finite cap distribution. Each coordinate is a sum of independent signs,
divided by the square root of the number of summands. Taking a square
number of summands gives rational centres. All tapes are equally weighted.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace DetANN

def bitSign (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem bitSign_sq (b : Bool) : bitSign b ^ 2 = 1 := by cases b <;> norm_num [bitSign]

@[simp] theorem mean_bitSign : mean bitSign = 0 := by
  norm_num [mean, Fintype.sum_bool, bitSign]

theorem cosh_term_nonneg (x : ℝ) (i : ℕ) :
    0 ≤ x ^ (2*i) / ((2*i).factorial : ℝ) :=
  div_nonneg ((even_two_mul i).pow_nonneg _) (by positivity)

theorem cosh_quad_le (x : ℝ) : 1 + x^2/2 ≤ cosh x := by
  have h := sum_le_hasSum (range 2) (fun i _ => cosh_term_nonneg x i) (hasSum_cosh x)
  norm_num [sum_range_succ, Nat.factorial] at h
  exact h

theorem exp_quad_le_cosh (x : ℝ) : exp (x^2/2 - x^4/4) ≤ cosh x := by
  let t := x^2/2
  have ht : 0 ≤ t := by unfold t; positivity
  have hpos : 0 < 1+t := by positivity
  have hm := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hm
  have h : t-t^2 ≤ 1 - (1+t)⁻¹ := by
    have hh : (1+t)⁻¹ ≤ 1 - (t-t^2) := by
      rw [inv_eq_one_div, div_le_iff₀ hpos]
      nlinarith [pow_nonneg ht 3]
    linarith
  apply le_trans _ (cosh_quad_le x)
  change exp _ ≤ 1 + t
  rw [← Real.le_log_iff_exp_le hpos, show x^2/2 - x^4/4 = t-t^2 by unfold t; ring]
  linarith

variable {ι J : Type*} [Fintype ι] [Fintype J]

def mgf {Ω : Type*} [Fintype Ω] (G : Ω → Vec ι) (x : Vec ι) : ℝ :=
  mean fun ω => exp (ip (G ω) x)

def signs (s : ι → Bool) : Vec ι := fun i => bitSign (s i)

theorem signs_mgf [DecidableEq ι] (x : Vec ι) :
    mgf signs x = ∏ i, cosh (x i) := by
  have he (r : ℝ) : mean (fun b => exp (bitSign b * r)) = cosh r := by
    simp [mean, bitSign, cosh_eq]
  unfold mgf
  simp only [ip, signs, exp_sum]
  rw [mean_pi_prod (f := fun i b => exp (bitSign b * x i))]
  simp only [he]

theorem signs_mgf_le [DecidableEq ι] (x : Vec ι) : mgf signs x ≤ exp (sqn x/2) := by
  rw [signs_mgf, sqn_eq, div_eq_mul_inv, sum_mul, exp_sum]
  exact prod_le_prod (fun i _ => (cosh_pos (x i)).le)
    (fun i _ => by simpa only [div_eq_mul_inv] using cosh_le_exp_half_sq (x i))

theorem signs_mgf_ge [DecidableEq ι] (x : Vec ι) :
    exp (sqn x/2 - sqn x ^ 2/4) ≤ mgf signs x := by
  rw [signs_mgf]
  calc
    _ ≤ exp (∑ i, ((x i)^2/2 - (x i)^4/4)) := by
      rw [exp_le_exp, sum_sub_distrib]
      have h := sum_fourth_le x
      simp only [div_eq_mul_inv, ← sum_mul]
      rw [← sqn_eq]
      linarith
    _ ≤ _ := by
      rw [exp_sum]
      exact prod_le_prod (fun _ _ => (exp_pos _).le) fun i _ => exp_quad_le_cosh _

/-- Average scaled by the square root of the repeat count. -/
def centre (s : J → ι → Bool) : Vec ι :=
  (√(Fintype.card J : ℝ))⁻¹ • ∑ j, signs (s j)

theorem centre_mgf [DecidableEq ι] [DecidableEq J] (x : Vec ι) :
    mgf (centre (J := J)) x =
      mgf signs ((√(Fintype.card J : ℝ))⁻¹ • x) ^ Fintype.card J := by
  unfold mgf centre
  simp only [ip_smul_left, ip_sum_left, mul_sum, exp_sum, ip_smul_right]
  rw [mean_pi_prod (f := fun (_ : J) s =>
    exp ((√(Fintype.card J : ℝ))⁻¹ * ip (signs s) x))]
  simp

theorem centre_mgf_le [DecidableEq ι] [DecidableEq J] [Nonempty J] (x : Vec ι) :
    mgf (centre (J := J)) x ≤ exp (sqn x/2) := by
  have hJ : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  rw [centre_mgf]
  refine (pow_le_pow_left₀ (mean_nonneg fun _ => (exp_pos _).le)
    (signs_mgf_le _) _).trans_eq ?_
  rw [← exp_nat_mul, sqn_smul, inv_pow, Real.sq_sqrt hJ.le]
  congr 1
  field_simp

theorem centre_mgf_ge [DecidableEq ι] [DecidableEq J] [Nonempty J] (x : Vec ι) :
    exp (sqn x/2 - sqn x ^ 2 / (4 * (Fintype.card J : ℝ))) ≤ mgf (centre (J := J)) x := by
  have hJ : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  rw [centre_mgf]
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (exp_pos _).le (signs_mgf_ge _) _)
  rw [← exp_nat_mul, sqn_smul, inv_pow, Real.sq_sqrt hJ.le]
  congr 1
  field_simp

end DetANN
