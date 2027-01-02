import DetANN.Signs

/-!
Exponential bounds for finite cap samples. The lower bound uses a change
of measure expressed entirely as finite inequalities on weighted sums.
-/

noncomputable section
open Real Finset
open scoped Classical
namespace DetANN

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

def Upper (G : Ω → Vec ι) : Prop := ∀ y, mgf G y ≤ exp (sqn y/2)

def hit (G : Ω → Vec ι) (x : Vec ι) (u : ℝ) (s : Ω) : Prop :=
  u ≤ ip (G s) x

theorem upper_cap {G : Ω → Vec ι} (hg : Upper G) {x : Vec ι} (hx : sqn x = 1)
    {u : ℝ} (hu : 0 ≤ u) : mass (hit G x u) ≤ exp (-(u^2/2)) := by
  have h : exp (u^2) * mass (hit G x u) ≤ mgf G (u • x) := by
    refine markov (fun _ => (exp_pos _).le) ?_
    intro s hs
    rw [exp_le_exp, ip_smul_right, sq]
    exact mul_le_mul_of_nonneg_left hs hu
  have hh := h.trans (hg (u • x))
  rw [sqn_smul, hx, mul_one] at hh
  apply le_of_mul_le_mul_left _ (exp_pos (u^2))
  rw [← exp_add]
  exact hh.trans_eq (by congr 1; ring)

/-- Chernoff's estimate for a vector whose norm is only bounded above. -/
theorem upper_scaled {G : Ω → Vec ι} (hg : Upper G) (x : Vec ι)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (hx : sqn x ≤ v) :
    mass (hit G x u) ≤ exp (-(u^2/(2*v))) := by
  have h : exp (u/v*u) * mass (hit G x u) ≤ mgf G ((u/v) • x) := by
    refine markov (fun _ => (exp_pos _).le) ?_
    intro s hs
    rw [exp_le_exp, ip_smul_right]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  have hh := h.trans (hg ((u/v) • x))
  rw [sqn_smul] at hh
  apply le_of_mul_le_mul_left _ (exp_pos (u/v*u))
  rw [← exp_add]
  apply hh.trans
  rw [exp_le_exp]
  calc
    _ ≤ (u/v)^2 * v / 2 := by gcongr
    _ = _ := by field_simp; ring

/-- Exceptional mass measured with density exp ⟨G,y⟩. -/
theorem tilt_bad {G : Ω → Vec ι} (hg : Upper G) (y d : Vec ι)
    (hd : sqn d ≤ 1) (P : Ω → Prop)
    (hp : ∀ s, P s → ip y d + 4 ≤ ip (G s) d) :
    mean (fun s => exp (ip (G s) y) * mark (P s)) ≤ exp (sqn y/2 - 8) := by
  let C := -(4 * (ip y d + 4))
  calc
    _ ≤ mean (fun s => exp C * exp (ip (G s) (y + (4 : ℝ) • d))) := by
      apply mean_mono
      intro s
      by_cases hs : P s
      · rw [mark_of_true hs, mul_one, ← exp_add, exp_le_exp, ip_add_right, ip_smul_right]
        unfold C
        linarith [hp s hs]
      · rw [mark_of_false hs, mul_zero]
        positivity
    _ = exp C * mgf G (y + (4:ℝ) • d) := mean_scale _ _
    _ ≤ exp C * exp (sqn (y + (4:ℝ) • d)/2) :=
      mul_le_mul_of_nonneg_left (hg _) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add, exp_le_exp, sqn_add, ip_smul_right, sqn_smul]
      unfold C
      linarith

private theorem exp_reserve (r : ℝ) :
    exp (r-2) + 3 * exp (r-8) ≤ exp (r-1) := by
  have h1 : 2 * exp (r-2) ≤ exp (r-1) := by
    calc
      _ ≤ exp 1 * exp (r-2) := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp 1]) (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  have h6 : 3 * exp (r-8) ≤ exp (r-2) := by
    calc
      _ ≤ exp 6 * exp (r-8) := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp 6]) (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  linarith

/-- A simultaneous two-threshold bound from one vector with margins. -/
theorem joint_lower {G : Ω → Vec ι} (hg : Upper G)
    {x z y : Vec ι} (hx : sqn x = 1) (hz : sqn z = 1)
    {u v M : ℝ} (hM : 0 < M) (hy : sqn y ≤ M^2)
    (ha : u + 4 ≤ ip y x) (hb : v + 4 ≤ ip y z)
    (hl : exp (sqn y/2 - 1) ≤ mgf G y) :
    exp (-(M^2/2) - 4*M - 2) ≤
      mass (fun s => hit G x u s ∧ hit G z v s) := by
  let P (s : Ω) := hit G x u s ∧ hit G z v s
  let A (s : Ω) := ¬ hit G x u s
  let B (s : Ω) := ¬ hit G z v s
  let R := sqn y + 4*M
  let C (s : Ω) := R < ip (G s) y
  let W (s : Ω) := exp (ip (G s) y)
  have a : mean (fun s => W s * mark (A s)) ≤ exp (sqn y/2 - 8) := by
    refine tilt_bad hg y ((-1:ℝ) • x) (by rw [sqn_smul, hx]; norm_num) A ?_
    intro s hs
    rw [ip_smul_right, ip_smul_right]
    have h : ip (G s) x < u := lt_of_not_ge hs
    linarith
  have b : mean (fun s => W s * mark (B s)) ≤ exp (sqn y/2 - 8) := by
    refine tilt_bad hg y ((-1:ℝ) • z) (by rw [sqn_smul, hz]; norm_num) B ?_
    intro s hs
    rw [ip_smul_right, ip_smul_right]
    have h : ip (G s) z < v := lt_of_not_ge hs
    linarith
  have c : mean (fun s => W s * mark (C s)) ≤ exp (sqn y/2 - 8) := by
    have hu : sqn (M⁻¹ • y) ≤ 1 := by
      rw [sqn_smul]
      calc
        _ ≤ M⁻¹ ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_left hy (sq_nonneg _)
        _ = 1 := by field_simp
    refine tilt_bad hg y (M⁻¹ • y) hu C ?_
    intro s hs
    change sqn y + 4*M < ip (G s) y at hs
    rw [ip_smul_right, ip_smul_right, ip_self]
    field_simp
    linarith
  have cover (s : Ω) :
      W s ≤ exp R * mark (P s) + W s * mark (A s) +
        W s * mark (B s) + W s * mark (C s) := by
    have np : 0 ≤ exp R * mark (P s) := mul_nonneg (exp_pos _).le (mark_nonneg _)
    have w0 : 0 ≤ W s := (exp_pos _).le
    have na := mul_nonneg w0 (mark_nonneg (A s))
    have nb := mul_nonneg w0 (mark_nonneg (B s))
    have nc := mul_nonneg w0 (mark_nonneg (C s))
    by_cases h1 : A s
    · rw [mark_of_true h1]; linarith
    by_cases h2 : B s
    · rw [mark_of_true h2]; linarith
    by_cases h3 : C s
    · rw [mark_of_true h3]; linarith
    have hP : P s := ⟨not_not.mp h1, not_not.mp h2⟩
    have hW : W s ≤ exp R := exp_le_exp.mpr (le_of_not_gt h3)
    rw [mark_of_true hP]
    linarith
  have hsum := mean_mono cover
  rw [mean_add, mean_add, mean_add, mean_scale] at hsum
  change exp (sqn y/2-1) ≤ mean W at hl
  change _ ≤ mass P
  apply le_of_mul_le_mul_left _ (exp_pos R)
  rw [← exp_add]
  apply le_trans (b := exp (sqn y/2-2))
  · rw [exp_le_exp]
    unfold R
    linarith
  · unfold mass
    linarith [exp_reserve (sqn y/2)]

theorem joint_signs [DecidableEq ι] {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    {x z y : Vec ι} (hx : sqn x = 1) (hz : sqn z = 1)
    {u v M : ℝ} (hM : 0 < M) (hy : sqn y ≤ M^2)
    (ha : u + 4 ≤ ip y x) (hb : v + 4 ≤ ip y z)
    (hJ : M^4 ≤ 4 * (Fintype.card J : ℝ)) :
    exp (-(M^2/2) - 4*M - 2) ≤
      mass (fun s : J → ι → Bool => hit centre x u s ∧ hit centre z v s) := by
  refine joint_lower (fun z => centre_mgf_le z) hx hz hM hy ha hb ?_
  apply le_trans _ (centre_mgf_ge y)
  rw [exp_le_exp]
  apply sub_le_sub_left
  rw [div_le_iff₀ (by positivity : 0 < 4 * (Fintype.card J : ℝ)), one_mul]
  have h := pow_le_pow_left₀ (sqn_nonneg y) hy 2
  rw [← pow_mul] at h
  exact h.trans hJ

end DetANN
