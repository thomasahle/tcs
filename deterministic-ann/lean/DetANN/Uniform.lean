import DetANN.SignMatrix

/-!
One empirical fourth-order tensor protects every real direction. We do not
take any union bound over the ambient unit sphere.
-/
noncomputable section
open Real Finset
open scoped Classical
namespace DetANN

abbrev Maps (M K ι : Type*) := M → Mat K ι

variable {ι K M : Type*} [Fintype ι] [Fintype K] [Fintype M]
  [DecidableEq ι] [DecidableEq K] [DecidableEq M]

def fluctuation (F : Maps M K ι) : Vec (Four ι) :=
  fun p => empirical (quadCell p) F - mean (quadCell (K := K) p)

def tensorCost (F : Maps M K ι) := sqn (fluctuation F)

omit [DecidableEq M] in
theorem contraction (F : Maps M K ι) (x : Vec ι) :
    mean (fun j => sqErr x (F j)^2) - mean (fun A : Mat K ι => sqErr x A^2) =
      ip (fourth x) (fluctuation F) := by
  simp only [square_expand, mean_sum, mean_scale]
  rw [ip]
  simp only [fluctuation, empirical, mul_sub, sum_sub_distrib]

omit [DecidableEq M] in
theorem simultaneous [Nonempty K] (F : Maps M K ι)
    {r : ℝ} (hr : 0 ≤ r) (ht : tensorCost F ≤ r^2)
    {x : Vec ι} (hx : sqn x = 1) :
    mean (fun j => sqErr x (F j)^2) ≤ rowCost 1 / Fintype.card K + r := by
  have hh := ip_sq_le (fourth x) (fluctuation F)
  rw [fourth_norm hx, one_mul] at hh
  have hc : ip (fourth x) (fluctuation F) ≤ r := by
    nlinarith [hh.trans ht]
  linarith [contraction F x, projection_second (K := K) hx]

def distorted (δ : ℝ) (x : Vec ι) (A : Mat K ι) := δ < |sqErr x A|

omit [DecidableEq M] in
theorem distortion_mass [Nonempty K] (F : Maps M K ι)
    {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) (ht : tensorCost F ≤ r^2)
    {x : Vec ι} (hx : sqn x = 1) :
    δ^2 * mass (fun j => distorted δ x (F j)) ≤ rowCost 1 / Fintype.card K + r := by
  apply le_trans _ (simultaneous F hr ht hx)
  refine markov (fun _ => sq_nonneg _) ?_
  intro j hj
  have h : δ < |sqErr x (F j)| := hj
  simpa only [sq_abs] using pow_le_pow_left₀ hδ.le h.le 2

def tensorBound (d m : ℕ) := (d:ℝ)^4 * (4 * momentC / m)

theorem tensor_average [Nonempty K] [Nonempty M] :
    mean (tensorCost (ι := ι) (K := K) (M := M)) ≤
      tensorBound (Fintype.card ι) (Fintype.card M) := by
  have hc := momentC_pos
  have step (p : Four ι) :
      mean (fun F : Maps M K ι => fluctuation F p ^ 2) ≤ 4 * momentC / Fintype.card M := by
    have h := sample_moment (K := M) (quadCell (K := K) p) (p := 1) (by decide)
    simp only [Nat.cast_one, mul_one, pow_one] at h
    have hs : mean (fun A : Mat K ι => quadCell p A ^ 2) ≤ 1 :=
      (mean_mono (quad_sq p)).trans_eq (mean_const _)
    apply le_trans h
    exact mul_le_of_le_one_right (by positivity) hs
  unfold tensorCost
  simp only [sqn_eq]
  rw [mean_sum]
  calc
    _ ≤ ∑ _p : Four ι, 4 * momentC / (Fintype.card M : ℝ) := sum_le_sum fun p _ => step p
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, Four, Pair, Fintype.card_prod,
        Nat.cast_mul, tensorBound]
      ring

end DetANN
