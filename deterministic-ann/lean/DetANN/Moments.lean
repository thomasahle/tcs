import DetANN.Signs
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-!
Sign-sum moments and symmetrization for a finite independent product.
A deliberately loose polynomial dependence on the moment order suffices
for the basic projection family.
-/
noncomputable section
open Real Finset
open scoped Classical
namespace DetANN

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

theorem mean_equiv (e : ι ≃ Ω) (g : Ω → ℝ) :
    mean (fun x => g (e x)) = mean g := by
  unfold mean
  rw [Equiv.sum_comp, Fintype.card_congr e]

theorem mean_div (f : Ω → ℝ) (r : ℝ) :
    mean (fun x => f x / r) = mean f / r := by
  simp only [div_eq_mul_inv, mean_mul_const]

theorem jensen_pow [Nonempty Ω] (f : Ω → ℝ) (n : ℕ)
    (hf : ∀ i, 0 ≤ f i) : mean f ^ n ≤ mean fun i => f i ^ n := by
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hw : ∑ _ : Ω, (Fintype.card Ω : ℝ)⁻¹ = 1 := by simp [hc.ne']
  have h := (convexOn_pow (𝕜 := ℝ) n).map_sum_le (p := f)
    (fun _ _ => by positivity) hw (fun i _ => hf i)
  simpa only [smul_eq_mul, ← sum_mul, mean, div_eq_mul_inv,
    mul_comm (Fintype.card Ω : ℝ)⁻¹] using h

theorem jensen_even [Nonempty Ω] (f : Ω → ℝ) (n : ℕ) :
    mean f ^ (2*n) ≤ mean fun i => f i ^ (2*n) := by
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hw : ∑ _ : Ω, (Fintype.card Ω : ℝ)⁻¹ = 1 := by simp [hc.ne']
  have h := (Even.convexOn_pow (𝕜 := ℝ) (even_two_mul n)).map_sum_le (p := f)
    (fun _ _ => by positivity) hw (fun i _ => Set.mem_univ _)
  simpa only [smul_eq_mul, ← sum_mul, mean, div_eq_mul_inv,
    mul_comm (Fintype.card Ω : ℝ)⁻¹] using h

theorem diff_even (a b : ℝ) (n : ℕ) :
    (a-b)^(2*n) ≤ (4:ℝ)^n * ((a^(2*n) + b^(2*n))/2) := by
  have h := (Even.convexOn_pow (𝕜 := ℝ) (even_two_mul n)).2
    (Set.mem_univ a) (Set.mem_univ (-b))
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, (even_two_mul n).neg_pow] at h
  rw [show (1:ℝ)/2*a + 1/2*(-b) = (a-b)/2 by ring, div_pow, pow_mul (2:ℝ) 2 n,
    show (2:ℝ)^2 = 4 by norm_num] at h
  rw [div_le_iff₀ (by positivity)] at h
  exact h.trans_eq (by ring)

/-- A rational upper bound on the sign-sum moment constant, so the
projection hypotheses can be tested using only finite arithmetic. -/
def momentC : ℝ := 8

theorem momentC_ge : 4 * exp (1/2) ≤ momentC := by
  have hh := add_one_le_exp (-(1/2:ℝ))
  rw [exp_neg,le_inv_comm₀ (by norm_num) (exp_pos _)] at hh
  unfold momentC
  norm_num at hh
  linarith

theorem momentC_pos : 0 < momentC := by unfold momentC; positivity

theorem signs_cosh [DecidableEq ι] (v : Vec ι) :
    mean (fun s => cosh (ip (signs s) v)) ≤ exp (sqn v/2) := by
  have h := signs_mgf_le ((-1 : ℝ) • v)
  unfold mgf at h
  simp only [ip_smul_right, sqn_smul, neg_one_mul, neg_sq, one_pow, one_mul] at h
  simp only [cosh_eq, mean_div, mean_add]
  have h' := signs_mgf_le v
  unfold mgf at h'
  linarith

theorem sign_moment [DecidableEq ι] {p : ℕ} (hp : 0 < p) (v : Vec ι) :
    mean (fun s => ip (signs s) v ^ (2*p)) ≤
      (momentC * p * sqn v)^p := by
  by_cases hv : sqn v = 0
  · have hv' := (sqn_zero_iff v).mp hv
    have hh : 2*p ≠ 0 := by omega
    rw [hv, mul_zero, zero_pow hp.ne']
    simp [hv', zero_pow hh]
  have hv0 := lt_of_le_of_ne (sqn_nonneg v) (Ne.symm hv)
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp
  let r := √((p:ℝ)/sqn v)
  have hr : r ^ 2 = p / sqn v := sq_sqrt (by positivity)
  have hr' : 0 < r := sqrt_pos_of_pos (by positivity)
  have he (s : ι → Bool) :
      ip (signs s) v ^ (2*p) * (r^2)^p ≤
        (↑(2*p).factorial : ℝ) * cosh (ip (signs s) (r • v)) := by
    let a := ip (signs s) (r • v)
    have h := le_hasSum (hasSum_cosh a) p (fun j _ => cosh_term_nonneg a j)
    rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos (2*p) :
      (0:ℝ) < ↑(2*p).factorial)] at h
    rw [mul_comm (↑(2*p).factorial : ℝ)]
    apply le_trans (le_of_eq ?_) h
    unfold a
    rw [ip_smul_right, mul_pow, ← pow_mul, mul_comm]
  have hfac : (↑(2*p).factorial : ℝ) ≤ ((2:ℝ)*p)^(2*p) := by
    exact_mod_cast Nat.factorial_le_pow (2*p)
  have hsq : sqn (r • v) = p := by
    rw [sqn_smul, hr]
    field_simp
  have h := mean_mono he
  rw [mean_mul_const, mean_scale] at h
  apply le_of_mul_le_mul_right _ (pow_pos (pow_pos hr' 2) p)
  apply le_trans h
  apply le_trans (mul_le_mul_of_nonneg_left (signs_cosh _) (by positivity))
  apply le_trans (mul_le_mul_of_nonneg_right hfac (exp_pos _).le)
  rw [hsq, hr, show (p:ℝ)/2 = (p:ℝ)*(1/2) by ring, exp_nat_mul,
    pow_mul ((2:ℝ)*p), ← mul_pow, ← mul_pow]
  refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right momentC_ge hp0.le) hv0.le)
      (by positivity)) p)
  congr 1
  field_simp
  ring

theorem product_moment [DecidableEq ι] {p : ℕ} (hp : 0 < p)
    {v w : Vec ι} (hv : sqn v = 1) (hw : sqn w = 1) :
    mean (fun s => (ip (signs s) v * ip (signs s) w) ^ (2*p)) ≤
        (momentC * (2*p))^(2*p) := by
  have h (s : ι → Bool) :
      (ip (signs s) v * ip (signs s) w) ^ (2*p) ≤
      (ip (signs s) v ^ (2*(2*p)) + ip (signs s) w ^ (2*(2*p)))/2 := by
    rw [mul_pow, mul_comm 2 (2*p), pow_mul _ (2*p) 2, pow_mul _ (2*p) 2]
    nlinarith [sq_nonneg (ip (signs s) v^(2*p) - ip (signs s) w^(2*p))]
  have h' := mean_mono h
  rw [mean_div, mean_add] at h'
  have hv' := sign_moment (show 0 < 2*p by omega) v
  have hw' := sign_moment (show 0 < 2*p by omega) w
  rw [hv, mul_one, Nat.cast_mul, Nat.cast_ofNat] at hv'
  rw [hw, mul_one, Nat.cast_mul, Nat.cast_ofNat] at hw'
  linarith

end DetANN
