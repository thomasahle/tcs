import BRW.GaussianShift
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace GaussianBRW

open ProbabilityTheory
open scoped BigOperators NNReal

/-- Finite-dimensional change of measure for a translated scalar Gaussian path.

This is the exact density identity obtained by multiplying the one-step
translation likelihood ratios over a path of length `m`.  It is stated at the
finite-dimensional density level, so no path-space measure or filtration is
implicit in the theorem. -/
theorem gaussian_path_pdf_shift_ratio
    (m : ℕ) (μ t : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (y : Fin m → ℝ) :
    (∏ i : Fin m, gaussianPDFReal (μ + t) v (μ + y i)) =
      Real.exp (∑ i : Fin m,
        (t * y i / (v : ℝ) - t ^ 2 / (2 * (v : ℝ)))) *
        (∏ i : Fin m, gaussianPDFReal μ v (μ + y i)) := by
  classical
  calc
    (∏ i : Fin m, gaussianPDFReal (μ + t) v (μ + y i)) =
        ∏ i : Fin m,
          (Real.exp (t * y i / (v : ℝ) - t ^ 2 / (2 * (v : ℝ))) *
            gaussianPDFReal μ v (μ + y i)) := by
      apply Finset.prod_congr rfl
      intro i hi
      exact gaussian_pdf_centered_shift_ratio μ t v hv (y i)
    _ = (∏ i : Fin m,
          Real.exp (t * y i / (v : ℝ) - t ^ 2 / (2 * (v : ℝ)))) *
          (∏ i : Fin m, gaussianPDFReal μ v (μ + y i)) := by
      rw [Finset.prod_mul_distrib]
    _ = Real.exp (∑ i : Fin m,
          (t * y i / (v : ℝ) - t ^ 2 / (2 * (v : ℝ)))) *
          (∏ i : Fin m, gaussianPDFReal μ v (μ + y i)) := by
      rw [← Real.exp_sum]

/-- The path likelihood exponent can be collected into the endpoint sum and
path length. -/
theorem gaussian_path_pdf_shift_ratio_sum
    (m : ℕ) (μ t : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (y : Fin m → ℝ) :
    (∏ i : Fin m, gaussianPDFReal (μ + t) v (μ + y i)) =
      Real.exp
        (t * (∑ i : Fin m, y i) / (v : ℝ) -
          (m : ℝ) * t ^ 2 / (2 * (v : ℝ))) *
        (∏ i : Fin m, gaussianPDFReal μ v (μ + y i)) := by
  rw [gaussian_path_pdf_shift_ratio m μ t v hv y]
  congr 1
  have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have h₁ : (∑ i : Fin m, t * y i / (v : ℝ)) =
      t * (∑ i : Fin m, y i) / (v : ℝ) := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    rw [← Finset.mul_sum]
  have h₂ : (∑ _i : Fin m, t ^ 2 / (2 * (v : ℝ))) =
      (m : ℝ) * t ^ 2 / (2 * (v : ℝ)) := by
    simp [Finset.sum_const, nsmul_eq_mul] <;> field_simp [hvR] <;> ring
  rw [Finset.sum_sub_distrib, h₁, h₂]

/-! The next two lemmas are the finite-dimensional tilted-tube bounds.  They
are purely pointwise consequences of the density identity above.  A separate
path-space construction is still needed to turn them into the stochastic
statement in the paper. -/

theorem gaussian_path_pdf_shift_ratio_lower_of_sum_bound
    (m : ℕ) (μ t : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (w : ℝ)
    (y : Fin m → ℝ) (hsum : |∑ i : Fin m, y i| ≤ w) :
    Real.exp
        (-((m : ℝ) * t ^ 2 / (2 * (v : ℝ))) - |t| * w / (v : ℝ)) *
        (∏ i : Fin m, gaussianPDFReal μ v (μ + y i)) ≤
      (∏ i : Fin m, gaussianPDFReal (μ + t) v (μ + y i)) := by
  have hvRpos : 0 < (v : ℝ) := by
    exact_mod_cast (show 0 < v from pos_of_ne_zero hv)
  have hbase : 0 ≤ ∏ i : Fin m, gaussianPDFReal μ v (μ + y i) := by
    exact Finset.prod_nonneg (fun i hi => gaussianPDFReal_nonneg _ _ _)
  have hprod : |t * (∑ i : Fin m, y i)| ≤ |t| * w := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
  have hlin : -(|t| * w) ≤ t * (∑ i : Fin m, y i) := by
    exact (neg_le_neg hprod).trans (neg_abs_le _)
  have hlin_div : -(|t| * w) / (v : ℝ) ≤
      t * (∑ i : Fin m, y i) / (v : ℝ) :=
    div_le_div_of_nonneg_right hlin (le_of_lt hvRpos)
  have hlin_div' : -(|t| * w / (v : ℝ)) ≤
      t * (∑ i : Fin m, y i) / (v : ℝ) := by
    convert hlin_div using 1 <;> ring
  have hexp :
      -((m : ℝ) * t ^ 2 / (2 * (v : ℝ))) - |t| * w / (v : ℝ) ≤
        t * (∑ i : Fin m, y i) / (v : ℝ) -
          (m : ℝ) * t ^ 2 / (2 * (v : ℝ)) := by
    calc
      -((m : ℝ) * t ^ 2 / (2 * (v : ℝ))) - |t| * w / (v : ℝ) =
          -(|t| * w / (v : ℝ)) -
            (m : ℝ) * t ^ 2 / (2 * (v : ℝ)) := by ring
      _ ≤ t * (∑ i : Fin m, y i) / (v : ℝ) -
          (m : ℝ) * t ^ 2 / (2 * (v : ℝ)) :=
        sub_le_sub_right hlin_div' _
  have hexp' := Real.exp_le_exp.mpr hexp
  have hmul := mul_le_mul_of_nonneg_right hexp' hbase
  rw [gaussian_path_pdf_shift_ratio_sum m μ t v hv y]
  exact hmul

theorem gaussian_path_pdf_shift_ratio_upper_of_sum_bound
    (m : ℕ) (μ t : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (w : ℝ)
    (y : Fin m → ℝ) (hsum : |∑ i : Fin m, y i| ≤ w) :
      (∏ i : Fin m, gaussianPDFReal (μ + t) v (μ + y i)) ≤
    Real.exp
        (-((m : ℝ) * t ^ 2 / (2 * (v : ℝ))) + |t| * w / (v : ℝ)) *
        (∏ i : Fin m, gaussianPDFReal μ v (μ + y i)) := by
  have hvRpos : 0 < (v : ℝ) := by
    exact_mod_cast (show 0 < v from pos_of_ne_zero hv)
  have hbase : 0 ≤ ∏ i : Fin m, gaussianPDFReal μ v (μ + y i) := by
    exact Finset.prod_nonneg (fun i hi => gaussianPDFReal_nonneg _ _ _)
  have hprod : |t * (∑ i : Fin m, y i)| ≤ |t| * w := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
  have hlin : t * (∑ i : Fin m, y i) ≤ |t| * w :=
    (le_abs_self _).trans hprod
  have hlin_div : t * (∑ i : Fin m, y i) / (v : ℝ) ≤
      |t| * w / (v : ℝ) :=
    div_le_div_of_nonneg_right hlin (le_of_lt hvRpos)
  have hexp :
      t * (∑ i : Fin m, y i) / (v : ℝ) -
          (m : ℝ) * t ^ 2 / (2 * (v : ℝ)) ≤
        -((m : ℝ) * t ^ 2 / (2 * (v : ℝ))) + |t| * w / (v : ℝ) := by
    calc
      t * (∑ i : Fin m, y i) / (v : ℝ) -
          (m : ℝ) * t ^ 2 / (2 * (v : ℝ)) ≤
          |t| * w / (v : ℝ) -
            (m : ℝ) * t ^ 2 / (2 * (v : ℝ)) :=
        sub_le_sub_right hlin_div _
      _ = -((m : ℝ) * t ^ 2 / (2 * (v : ℝ))) +
          |t| * w / (v : ℝ) := by ring
  have hexp' := Real.exp_le_exp.mpr hexp
  have hmul := mul_le_mul_of_nonneg_right hexp' hbase
  rw [gaussian_path_pdf_shift_ratio_sum m μ t v hv y]
  exact hmul

theorem gaussian_pair_path_pdf_shift_ratio
    (m : ℕ) (μ₁ μ₂ t₁ t₂ : ℝ) (v₁ v₂ : ℝ≥0)
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (y : Fin m → ℝ × ℝ) :
    (∏ i : Fin m,
      gaussianPDFReal (μ₁ + t₁) v₁ (μ₁ + (y i).1) *
        gaussianPDFReal (μ₂ + t₂) v₂ (μ₂ + (y i).2)) =
      Real.exp
        ((∑ i : Fin m,
          (t₁ * (y i).1 / (v₁ : ℝ) - t₁ ^ 2 / (2 * (v₁ : ℝ)))) +
         (∑ i : Fin m,
          (t₂ * (y i).2 / (v₂ : ℝ) - t₂ ^ 2 / (2 * (v₂ : ℝ))))) *
        ((∏ i : Fin m, gaussianPDFReal μ₁ v₁ (μ₁ + (y i).1)) *
         (∏ i : Fin m, gaussianPDFReal μ₂ v₂ (μ₂ + (y i).2))) := by
  classical
  calc
    (∏ i : Fin m,
      gaussianPDFReal (μ₁ + t₁) v₁ (μ₁ + (y i).1) *
        gaussianPDFReal (μ₂ + t₂) v₂ (μ₂ + (y i).2)) =
      (∏ i : Fin m, gaussianPDFReal (μ₁ + t₁) v₁ (μ₁ + (y i).1)) *
        (∏ i : Fin m, gaussianPDFReal (μ₂ + t₂) v₂ (μ₂ + (y i).2)) := by
      rw [Finset.prod_mul_distrib]
    _ =
      (Real.exp (∑ i : Fin m,
          (t₁ * (y i).1 / (v₁ : ℝ) - t₁ ^ 2 / (2 * (v₁ : ℝ)))) *
        (∏ i : Fin m, gaussianPDFReal μ₁ v₁ (μ₁ + (y i).1))) *
      (Real.exp (∑ i : Fin m,
          (t₂ * (y i).2 / (v₂ : ℝ) - t₂ ^ 2 / (2 * (v₂ : ℝ)))) *
        (∏ i : Fin m, gaussianPDFReal μ₂ v₂ (μ₂ + (y i).2))) := by
      rw [gaussian_path_pdf_shift_ratio m μ₁ t₁ v₁ hv₁
        (fun i ↦ (y i).1)]
      rw [gaussian_path_pdf_shift_ratio m μ₂ t₂ v₂ hv₂
        (fun i ↦ (y i).2)]
    _ =
      (Real.exp (∑ i : Fin m,
          (t₁ * (y i).1 / (v₁ : ℝ) - t₁ ^ 2 / (2 * (v₁ : ℝ)))) *
        Real.exp (∑ i : Fin m,
          (t₂ * (y i).2 / (v₂ : ℝ) - t₂ ^ 2 / (2 * (v₂ : ℝ))))) *
      ((∏ i : Fin m, gaussianPDFReal μ₁ v₁ (μ₁ + (y i).1)) *
       (∏ i : Fin m, gaussianPDFReal μ₂ v₂ (μ₂ + (y i).2))) := by
      ring
    _ =
      Real.exp
        ((∑ i : Fin m,
          (t₁ * (y i).1 / (v₁ : ℝ) - t₁ ^ 2 / (2 * (v₁ : ℝ)))) +
         (∑ i : Fin m,
          (t₂ * (y i).2 / (v₂ : ℝ) - t₂ ^ 2 / (2 * (v₂ : ℝ))))) *
        ((∏ i : Fin m, gaussianPDFReal μ₁ v₁ (μ₁ + (y i).1)) *
         (∏ i : Fin m, gaussianPDFReal μ₂ v₂ (μ₂ + (y i).2))) := by
      rw [Real.exp_add]

theorem gaussian_pair_path_pdf_shift_ratio_sum
    (m : ℕ) (μ₁ μ₂ t₁ t₂ : ℝ) (v₁ v₂ : ℝ≥0)
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (y : Fin m → ℝ × ℝ) :
    (∏ i : Fin m,
      gaussianPDFReal (μ₁ + t₁) v₁ (μ₁ + (y i).1) *
        gaussianPDFReal (μ₂ + t₂) v₂ (μ₂ + (y i).2)) =
      Real.exp
        (t₁ * (∑ i : Fin m, (y i).1) / (v₁ : ℝ) -
            (m : ℝ) * t₁ ^ 2 / (2 * (v₁ : ℝ)) +
         (t₂ * (∑ i : Fin m, (y i).2) / (v₂ : ℝ) -
            (m : ℝ) * t₂ ^ 2 / (2 * (v₂ : ℝ)))) *
        ((∏ i : Fin m, gaussianPDFReal μ₁ v₁ (μ₁ + (y i).1)) *
         (∏ i : Fin m, gaussianPDFReal μ₂ v₂ (μ₂ + (y i).2))) := by
  classical
  calc
    (∏ i : Fin m,
      gaussianPDFReal (μ₁ + t₁) v₁ (μ₁ + (y i).1) *
        gaussianPDFReal (μ₂ + t₂) v₂ (μ₂ + (y i).2)) =
      (∏ i : Fin m, gaussianPDFReal (μ₁ + t₁) v₁ (μ₁ + (y i).1)) *
        (∏ i : Fin m, gaussianPDFReal (μ₂ + t₂) v₂ (μ₂ + (y i).2)) := by
      rw [Finset.prod_mul_distrib]
    _ =
      (Real.exp
          (t₁ * (∑ i : Fin m, (y i).1) / (v₁ : ℝ) -
            (m : ℝ) * t₁ ^ 2 / (2 * (v₁ : ℝ))) *
        (∏ i : Fin m, gaussianPDFReal μ₁ v₁ (μ₁ + (y i).1))) *
      (Real.exp
          (t₂ * (∑ i : Fin m, (y i).2) / (v₂ : ℝ) -
            (m : ℝ) * t₂ ^ 2 / (2 * (v₂ : ℝ))) *
        (∏ i : Fin m, gaussianPDFReal μ₂ v₂ (μ₂ + (y i).2))) := by
      rw [gaussian_path_pdf_shift_ratio_sum m μ₁ t₁ v₁ hv₁
        (fun i ↦ (y i).1)]
      rw [gaussian_path_pdf_shift_ratio_sum m μ₂ t₂ v₂ hv₂
        (fun i ↦ (y i).2)]
    _ =
      Real.exp
        (t₁ * (∑ i : Fin m, (y i).1) / (v₁ : ℝ) -
            (m : ℝ) * t₁ ^ 2 / (2 * (v₁ : ℝ)) +
         (t₂ * (∑ i : Fin m, (y i).2) / (v₂ : ℝ) -
            (m : ℝ) * t₂ ^ 2 / (2 * (v₂ : ℝ)))) *
        ((∏ i : Fin m, gaussianPDFReal μ₁ v₁ (μ₁ + (y i).1)) *
         (∏ i : Fin m, gaussianPDFReal μ₂ v₂ (μ₂ + (y i).2))) := by
      calc
        (Real.exp
            (t₁ * (∑ i : Fin m, (y i).1) / (v₁ : ℝ) -
              (m : ℝ) * t₁ ^ 2 / (2 * (v₁ : ℝ))) *
          (∏ i : Fin m, gaussianPDFReal μ₁ v₁ (μ₁ + (y i).1))) *
          (Real.exp
            (t₂ * (∑ i : Fin m, (y i).2) / (v₂ : ℝ) -
              (m : ℝ) * t₂ ^ 2 / (2 * (v₂ : ℝ))) *
          (∏ i : Fin m, gaussianPDFReal μ₂ v₂ (μ₂ + (y i).2))) =
            (Real.exp
              (t₁ * (∑ i : Fin m, (y i).1) / (v₁ : ℝ) -
                (m : ℝ) * t₁ ^ 2 / (2 * (v₁ : ℝ))) *
             Real.exp
              (t₂ * (∑ i : Fin m, (y i).2) / (v₂ : ℝ) -
                (m : ℝ) * t₂ ^ 2 / (2 * (v₂ : ℝ)))) *
            ((∏ i : Fin m, gaussianPDFReal μ₁ v₁ (μ₁ + (y i).1)) *
             (∏ i : Fin m, gaussianPDFReal μ₂ v₂ (μ₂ + (y i).2))) := by
              ring
        _ = _ := by rw [← Real.exp_add]

theorem gaussian_pair_path_pdf_shift_ratio_lower_of_sum_bounds
    (m : ℕ) (μ₁ μ₂ t₁ t₂ : ℝ) (v₁ v₂ : ℝ≥0)
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (w₁ w₂ : ℝ)
    (y : Fin m → ℝ × ℝ)
    (h₁ : |∑ i : Fin m, (y i).1| ≤ w₁)
    (h₂ : |∑ i : Fin m, (y i).2| ≤ w₂) :
    Real.exp
        (-((m : ℝ) * t₁ ^ 2 / (2 * (v₁ : ℝ))) -
            |t₁| * w₁ / (v₁ : ℝ) +
         (-((m : ℝ) * t₂ ^ 2 / (2 * (v₂ : ℝ))) -
            |t₂| * w₂ / (v₂ : ℝ))) *
        ((∏ i : Fin m, gaussianPDFReal μ₁ v₁ (μ₁ + (y i).1)) *
         (∏ i : Fin m, gaussianPDFReal μ₂ v₂ (μ₂ + (y i).2))) ≤
      (∏ i : Fin m,
        gaussianPDFReal (μ₁ + t₁) v₁ (μ₁ + (y i).1) *
          gaussianPDFReal (μ₂ + t₂) v₂ (μ₂ + (y i).2)) := by
  classical
  have hb₁ : 0 ≤ ∏ i : Fin m, gaussianPDFReal μ₁ v₁ (μ₁ + (y i).1) := by
    exact Finset.prod_nonneg (fun i hi ↦ gaussianPDFReal_nonneg _ _ _)
  have hb₂ : 0 ≤ ∏ i : Fin m, gaussianPDFReal μ₂ v₂ (μ₂ + (y i).2) := by
    exact Finset.prod_nonneg (fun i hi ↦ gaussianPDFReal_nonneg _ _ _)
  have hs₁ : 0 ≤ ∏ i : Fin m,
      gaussianPDFReal (μ₁ + t₁) v₁ (μ₁ + (y i).1) := by
    exact Finset.prod_nonneg (fun i hi ↦ gaussianPDFReal_nonneg _ _ _)
  have hl₁ := gaussian_path_pdf_shift_ratio_lower_of_sum_bound
    m μ₁ t₁ v₁ hv₁ w₁ (fun i ↦ (y i).1) h₁
  have hl₂ := gaussian_path_pdf_shift_ratio_lower_of_sum_bound
    m μ₂ t₂ v₂ hv₂ w₂ (fun i ↦ (y i).2) h₂
  have hl₂nonneg : 0 ≤
      Real.exp (-((m : ℝ) * t₂ ^ 2 / (2 * (v₂ : ℝ))) -
        |t₂| * w₂ / (v₂ : ℝ)) *
        (∏ i : Fin m, gaussianPDFReal μ₂ v₂ (μ₂ + (y i).2)) := by
    exact mul_nonneg (Real.exp_pos _).le hb₂
  have hprod :
      (Real.exp (-((m : ℝ) * t₁ ^ 2 / (2 * (v₁ : ℝ))) -
          |t₁| * w₁ / (v₁ : ℝ)) *
        (∏ i : Fin m, gaussianPDFReal μ₁ v₁ (μ₁ + (y i).1))) *
      (Real.exp (-((m : ℝ) * t₂ ^ 2 / (2 * (v₂ : ℝ))) -
          |t₂| * w₂ / (v₂ : ℝ)) *
        (∏ i : Fin m, gaussianPDFReal μ₂ v₂ (μ₂ + (y i).2))) ≤
      (∏ i : Fin m, gaussianPDFReal (μ₁ + t₁) v₁ (μ₁ + (y i).1)) *
      (∏ i : Fin m, gaussianPDFReal (μ₂ + t₂) v₂ (μ₂ + (y i).2)) := by
    calc
      _ ≤ (∏ i : Fin m, gaussianPDFReal (μ₁ + t₁) v₁ (μ₁ + (y i).1)) *
          (Real.exp (-((m : ℝ) * t₂ ^ 2 / (2 * (v₂ : ℝ))) -
            |t₂| * w₂ / (v₂ : ℝ)) *
            (∏ i : Fin m, gaussianPDFReal μ₂ v₂ (μ₂ + (y i).2))) :=
        mul_le_mul_of_nonneg_right hl₁ hl₂nonneg
      _ ≤ _ := mul_le_mul_of_nonneg_left hl₂ hs₁
  calc
    _ =
      (Real.exp (-((m : ℝ) * t₁ ^ 2 / (2 * (v₁ : ℝ))) -
          |t₁| * w₁ / (v₁ : ℝ)) *
        (∏ i : Fin m, gaussianPDFReal μ₁ v₁ (μ₁ + (y i).1))) *
      (Real.exp (-((m : ℝ) * t₂ ^ 2 / (2 * (v₂ : ℝ))) -
          |t₂| * w₂ / (v₂ : ℝ)) *
        (∏ i : Fin m, gaussianPDFReal μ₂ v₂ (μ₂ + (y i).2))) := by
      rw [Real.exp_add]
      ring
    _ ≤ _ := hprod
    _ = _ := by rw [Finset.prod_mul_distrib]

theorem gaussian_pair_path_pdf_shift_ratio_upper_of_sum_bounds
    (m : ℕ) (μ₁ μ₂ t₁ t₂ : ℝ) (v₁ v₂ : ℝ≥0)
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (w₁ w₂ : ℝ)
    (y : Fin m → ℝ × ℝ)
    (h₁ : |∑ i : Fin m, (y i).1| ≤ w₁)
    (h₂ : |∑ i : Fin m, (y i).2| ≤ w₂) :
      (∏ i : Fin m,
        gaussianPDFReal (μ₁ + t₁) v₁ (μ₁ + (y i).1) *
          gaussianPDFReal (μ₂ + t₂) v₂ (μ₂ + (y i).2)) ≤
    Real.exp
        (-((m : ℝ) * t₁ ^ 2 / (2 * (v₁ : ℝ))) +
            |t₁| * w₁ / (v₁ : ℝ) +
         (-((m : ℝ) * t₂ ^ 2 / (2 * (v₂ : ℝ))) +
            |t₂| * w₂ / (v₂ : ℝ))) *
        ((∏ i : Fin m, gaussianPDFReal μ₁ v₁ (μ₁ + (y i).1)) *
         (∏ i : Fin m, gaussianPDFReal μ₂ v₂ (μ₂ + (y i).2))) := by
  classical
  have hb₁ : 0 ≤ ∏ i : Fin m, gaussianPDFReal μ₁ v₁ (μ₁ + (y i).1) := by
    exact Finset.prod_nonneg (fun i hi ↦ gaussianPDFReal_nonneg _ _ _)
  have hb₂ : 0 ≤ ∏ i : Fin m, gaussianPDFReal μ₂ v₂ (μ₂ + (y i).2) := by
    exact Finset.prod_nonneg (fun i hi ↦ gaussianPDFReal_nonneg _ _ _)
  have hs₁ : 0 ≤ ∏ i : Fin m,
      gaussianPDFReal (μ₁ + t₁) v₁ (μ₁ + (y i).1) := by
    exact Finset.prod_nonneg (fun i hi ↦ gaussianPDFReal_nonneg _ _ _)
  have hs₂ : 0 ≤ ∏ i : Fin m,
      gaussianPDFReal (μ₂ + t₂) v₂ (μ₂ + (y i).2) := by
    exact Finset.prod_nonneg (fun i hi ↦ gaussianPDFReal_nonneg _ _ _)
  have hu₁ := gaussian_path_pdf_shift_ratio_upper_of_sum_bound
    m μ₁ t₁ v₁ hv₁ w₁ (fun i ↦ (y i).1) h₁
  have hu₂ := gaussian_path_pdf_shift_ratio_upper_of_sum_bound
    m μ₂ t₂ v₂ hv₂ w₂ (fun i ↦ (y i).2) h₂
  have hu₁nonneg : 0 ≤
      Real.exp (-((m : ℝ) * t₁ ^ 2 / (2 * (v₁ : ℝ))) +
        |t₁| * w₁ / (v₁ : ℝ)) *
        (∏ i : Fin m, gaussianPDFReal μ₁ v₁ (μ₁ + (y i).1)) := by
    exact mul_nonneg (Real.exp_pos _).le hb₁
  have hprod :
      (∏ i : Fin m, gaussianPDFReal (μ₁ + t₁) v₁ (μ₁ + (y i).1)) *
      (∏ i : Fin m, gaussianPDFReal (μ₂ + t₂) v₂ (μ₂ + (y i).2)) ≤
      (Real.exp (-((m : ℝ) * t₁ ^ 2 / (2 * (v₁ : ℝ))) +
          |t₁| * w₁ / (v₁ : ℝ)) *
        (∏ i : Fin m, gaussianPDFReal μ₁ v₁ (μ₁ + (y i).1))) *
      (Real.exp (-((m : ℝ) * t₂ ^ 2 / (2 * (v₂ : ℝ))) +
          |t₂| * w₂ / (v₂ : ℝ)) *
        (∏ i : Fin m, gaussianPDFReal μ₂ v₂ (μ₂ + (y i).2))) := by
    calc
      _ ≤ (Real.exp (-((m : ℝ) * t₁ ^ 2 / (2 * (v₁ : ℝ))) +
            |t₁| * w₁ / (v₁ : ℝ)) *
          (∏ i : Fin m, gaussianPDFReal μ₁ v₁ (μ₁ + (y i).1))) *
          (∏ i : Fin m, gaussianPDFReal (μ₂ + t₂) v₂ (μ₂ + (y i).2)) :=
        mul_le_mul_of_nonneg_right hu₁ hs₂
      _ ≤ _ := mul_le_mul_of_nonneg_left hu₂ hu₁nonneg
  calc
    _ =
      (∏ i : Fin m, gaussianPDFReal (μ₁ + t₁) v₁ (μ₁ + (y i).1)) *
      (∏ i : Fin m, gaussianPDFReal (μ₂ + t₂) v₂ (μ₂ + (y i).2)) := by
        rw [Finset.prod_mul_distrib]
    _ ≤ _ := hprod
    _ = _ := by
      calc
        _ =
            (Real.exp (-((m : ℝ) * t₁ ^ 2 / (2 * (v₁ : ℝ))) +
              |t₁| * w₁ / (v₁ : ℝ)) *
             Real.exp (-((m : ℝ) * t₂ ^ 2 / (2 * (v₂ : ℝ))) +
              |t₂| * w₂ / (v₂ : ℝ))) *
            ((∏ i : Fin m, gaussianPDFReal μ₁ v₁ (μ₁ + (y i).1)) *
             (∏ i : Fin m, gaussianPDFReal μ₂ v₂ (μ₂ + (y i).2))) := by
              ring
        _ = _ := by rw [← Real.exp_add]

end GaussianBRW
