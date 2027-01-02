import DetANN.Moments

/-! A finite independent-sample moment estimate by exchanging paired draws. -/
noncomputable section
open Real Finset
open scoped Classical
namespace DetANN

variable {K Ω : Type*} [Fintype K] [DecidableEq K] [Fintype Ω]

def empirical (f : Ω → ℝ) (x : K → Ω) := mean fun i => f (x i)

theorem mean_empirical [Nonempty Ω] [Nonempty K] (f : Ω → ℝ) :
    mean (empirical (K := K) f) = mean f := by
  unfold empirical
  rw [mean_comm (fun x : K → Ω => fun i => f (x i))]
  simp only [mean_pi_one, mean_const]

abbrev Draws (K Ω : Type*) := (K → Ω) × (K → Ω)

def gapVector (f : Ω → ℝ) (x : Draws K Ω) : Vec K :=
  fun i => f (x.1 i) - f (x.2 i)

def swapAt (s : K → Bool) (x : Draws K Ω) : Draws K Ω :=
  (fun i => if s i then x.1 i else x.2 i,
   fun i => if s i then x.2 i else x.1 i)

omit [Fintype K] [DecidableEq K] [Fintype Ω] in
theorem swap_twice (s : K → Bool) (x : Draws K Ω) :
    swapAt s (swapAt s x) = x := by
  apply Prod.ext <;> funext i <;> cases h : s i <;> simp [swapAt, h]

def swapEquiv (s : K → Bool) : Draws K Ω ≃ Draws K Ω where
  toFun := swapAt s
  invFun := swapAt s
  left_inv := swap_twice s
  right_inv := swap_twice s

omit [DecidableEq K] [Fintype Ω] in
theorem swap_gap (f : Ω → ℝ) (s : K → Bool) (x : Draws K Ω) :
    empirical f (swapAt s x).1 - empirical f (swapAt s x).2 =
      ip (signs s) (gapVector f x) / Fintype.card K := by
  unfold empirical
  rw [← mean_sub, mean, ip]
  congr 1
  apply sum_congr rfl
  intro i _
  cases h : s i <;> simp [swapAt, signs, bitSign, gapVector, h]

theorem symmetrize [Nonempty Ω] [Nonempty K] (f : Ω → ℝ) (p : ℕ) :
    mean (fun x : K → Ω => (empirical f x - mean f)^(2*p)) ≤
      mean (fun w : Draws K Ω =>
        mean (fun s => (ip (signs s) (gapVector f w) / Fintype.card K)^(2*p))) := by
  let G (w : Draws K Ω) := (empirical f w.1 - empirical f w.2)^(2*p)
  apply le_trans (b := mean G)
  · rw [mean_prod_type]
    apply mean_mono
    intro x
    have h := jensen_even (fun y : K → Ω => empirical f x - empirical f y) p
    rw [mean_sub, mean_const, mean_empirical] at h
    exact h
  · rw [mean_comm (fun w : Draws K Ω => fun s =>
      (ip (signs s) (gapVector f w) / Fintype.card K)^(2*p))]
    refine le_of_eq (Eq.trans (mean_const (Ω := K → Bool) (mean G)).symm ?_)
    apply mean_congr
    intro s
    rw [← mean_equiv (swapEquiv s) G]
    exact mean_congr fun w => congrArg (· ^ (2*p)) (swap_gap f s w)

theorem mean_gap_power [Nonempty Ω] [Nonempty K] (f : Ω → ℝ) (p : ℕ) :
    mean (fun w : Draws K Ω => sqn (gapVector f w) ^ p) ≤
      (Fintype.card K : ℝ)^p * (4^p * mean (fun y => f y^(2*p))) := by
  let n := (Fintype.card K : ℝ)
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  have h (w : Draws K Ω) : sqn (gapVector f w)^p ≤
      n^p * (4^p * ((empirical (fun y => f y^(2*p)) w.1 +
        empirical (fun y => f y^(2*p)) w.2) / 2)) := by
    let d (i : K) := gapVector f w i ^ 2
    have hd : sqn (gapVector f w) = n * mean d := by
      rw [sqn_eq]
      change (∑ i, d i) = n * ((∑ i, d i) / n)
      field_simp
    rw [hd, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hn.le p)
    apply le_trans (jensen_pow d p (fun _ => sq_nonneg _))
    unfold empirical
    rw [← mean_add, ← mean_div, ← mean_scale]
    apply mean_mono
    intro i
    unfold d
    rw [← pow_mul]
    exact diff_even (f (w.1 i)) (f (w.2 i)) p
  apply (mean_mono h).trans_eq
  rw [mean_scale, mean_scale, mean_div, mean_add, mean_prod_type, mean_prod_type]
  simp only [mean_const, mean_empirical]
  unfold n
  ring

theorem sample_moment [Nonempty Ω] [Nonempty K] (f : Ω → ℝ) {p : ℕ} (hp : 0 < p) :
    mean (fun x : K → Ω => (empirical f x - mean f)^(2*p)) ≤
      (4 * momentC * p / Fintype.card K)^p * mean (fun y => f y^(2*p)) := by
  have hc : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have h0 := momentC_pos
  apply le_trans (symmetrize f p)
  calc
    _ ≤ mean (fun w : Draws K Ω => (momentC * p)^p *
          sqn (gapVector f w)^p / (Fintype.card K : ℝ)^(2*p)) := by
      apply mean_mono
      intro w
      simp only [div_pow, mean_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [← mul_pow]
      exact sign_moment hp _
    _ = (momentC * p)^p * mean (fun w : Draws K Ω => sqn (gapVector f w)^p)
          / (Fintype.card K : ℝ)^(2*p) := by rw [mean_div, mean_scale]
    _ ≤ (momentC * p)^p * ((Fintype.card K : ℝ)^p *
        (4^p * mean (fun y => f y^(2*p)))) / (Fintype.card K : ℝ)^(2*p) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mean_gap_power f p) (by positivity)) (by positivity)
    _ = _ := by
      rw [pow_mul, div_pow]
      simp only [mul_pow]
      field_simp
      ring

end DetANN
