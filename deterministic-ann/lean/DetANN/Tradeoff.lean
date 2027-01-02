import DetANN.CapBounds

/-! The two-cap minimization and the exponent frontier, including its endpoints. -/

noncomputable section
open Real
namespace DetANN

def energy (a γ : ℝ) : ℝ := (1 + γ^2 - 2*a*γ)/(1-a^2)
def updateExp (a γ : ℝ) : ℝ := energy a γ - 1
def queryExp (a γ : ℝ) : ℝ := energy a γ - γ^2

theorem denom_pos {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) : 0 < 1-a^2 := by nlinarith

theorem update_sq {a γ : ℝ} (hd : 0 < 1-a^2) :
    updateExp a γ = (γ-a)^2/(1-a^2) := by
  unfold updateExp energy
  field_simp
  ring

theorem query_sq {a γ : ℝ} (hd : 0 < 1-a^2) :
    queryExp a γ = (1-a*γ)^2/(1-a^2) := by
  unfold queryExp energy
  field_simp
  ring

theorem energy_ge_one {a : ℝ} (hd : 0 < 1-a^2) (γ : ℝ) : 1 ≤ energy a γ := by
  apply sub_nonneg.mp
  change 0 ≤ updateExp _ _
  rw [update_sq hd]
  positivity

theorem energy_ge_sq {a : ℝ} (hd : 0 < 1-a^2) (γ : ℝ) : γ^2 ≤ energy a γ := by
  apply sub_nonneg.mp
  change 0 ≤ queryExp _ _
  rw [query_sq hd]
  positivity

theorem frontier {a γ : ℝ} (hd : 0 < 1-a^2) (hlo : a ≤ γ) (hhi : a * γ ≤ 1) :
    √(queryExp a γ) + a * √(updateExp a γ) = √(1-a^2) := by
  rw [update_sq hd, query_sq hd, sqrt_div (sq_nonneg _), sqrt_div (sq_nonneg _),
    Real.sqrt_sq (sub_nonneg.mpr hhi), Real.sqrt_sq (sub_nonneg.mpr hlo)]
  have hs := Real.sqrt_pos_of_pos hd
  field_simp
  nlinarith [Real.sq_sqrt hd.le]

theorem alrw {c a γ : ℝ} (hc : 1 < c) (ha : a = 1 - 1/c)
    (hlo : a ≤ γ) (hhi : a * γ ≤ 1) :
    c * √(queryExp a γ) + (c-1) * √(updateExp a γ) = √(2*c-1) := by
  have hc0 : 0 < c := by linarith
  have hca : c*a = c-1 := by rw [ha]; field_simp
  have hsq : c^2 * (1-a^2) = 2*c-1 := by
    calc
      _ = c^2 - (c*a)^2 := by ring
      _ = _ := by rw [hca]; ring
  have hd : 0 < 1-a^2 := pos_of_mul_pos_right (hsq.trans_gt (by linarith)) (sq_nonneg _)
  rw [← hca, mul_assoc, ← mul_add, frontier hd hlo hhi, ← hsq,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc0.le]

theorem balanced {c a : ℝ} (hc : 1 < c) (ha : a = 1 - 1/c) :
    updateExp a 1 = 1/(2*c-1) ∧ queryExp a 1 = 1/(2*c-1) := by
  have hc0 : 0 < c := by linarith
  have ha0 : 0 < a := by rw [ha]; field_simp; linarith
  have ha1 : a < 1 := by rw [ha]; linarith [one_div_pos.mpr hc0]
  have hd := denom_pos ha0.le ha1
  have h2 : 0 < 2*c-1 := by linarith
  have he : updateExp a 1 = 1/(2*c-1) := by
    rw [update_sq hd]
    field_simp
    rw [ha]
    field_simp
    ring
  exact ⟨he, by simpa [queryExp, updateExp] using he⟩

/-- Monotonicity up to the point where a single constraint suffices. -/
theorem energy_mono {a b γ : ℝ} (ha : 0 < 1-a^2) (hb : 0 < 1-b^2)
    (hab : a ≤ b) (h₁ : a ≤ γ) (h₂ : b ≤ γ)
    (h₃ : a*γ ≤ 1) (h₄ : b*γ ≤ 1) :
    energy b γ ≤ energy a γ := by
  unfold energy
  rw [div_le_div_iff₀ hb ha, ← sub_nonneg]
  convert mul_nonneg (sub_nonneg.mpr hab)
    (add_nonneg (mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₄))
      (mul_nonneg (sub_nonneg.mpr h₂) (sub_nonneg.mpr h₃))) using 1
  ring

variable {ι : Type*} [Fintype ι]

theorem cap_witness {x z : Vec ι} (hx : sqn x = 1) (hz : sqn z = 1)
    {a γ : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hlo : a ≤ γ)
    (hhi : a*γ ≤ 1) (hb : a ≤ ip x z) :
    ∃ y : Vec ι, 1 ≤ ip y x ∧ γ ≤ ip y z ∧ sqn y ≤ energy a γ := by
  have hd := denom_pos ha ha1
  by_cases h : γ ≤ ip x z
  · exact ⟨x, by rw [ip_self, hx], h, hx.trans_le (energy_ge_one hd γ)⟩
  by_cases h' : 1 ≤ ip x z * γ
  · refine ⟨γ • z, ?_, ?_, ?_⟩
    · rw [ip_smul_left, ip_comm, mul_comm]; exact h'
    · rw [ip_smul_left, ip_self, hz, mul_one]
    · rw [sqn_smul, hz, mul_one]; exact energy_ge_sq hd γ
  let b := ip x z
  have h1 : b < 1 := by
    by_contra! h1
    have hγ : 1 < γ := h1.trans_lt (lt_of_not_ge h)
    apply h'
    exact one_le_mul_of_one_le_of_one_le h1 hγ.le
  have hd' : 0 < 1-b^2 := denom_pos (ha.trans hb) h1
  let A := (1-b*γ)/(1-b^2)
  let B := (γ-b)/(1-b^2)
  let y := A • x + B • z
  have hyx : ip y x = 1 := by
    unfold y
    rw [ip_add_left, ip_smul_left, ip_smul_left,
      ip_self, hx, ip_comm z x]
    change A * 1 + B * b = 1
    unfold A B
    field_simp
    ring
  have hyz : ip y z = γ := by
    unfold y
    rw [ip_add_left, ip_smul_left, ip_smul_left, ip_self, hz]
    change A * b + B * 1 = γ
    unfold A B
    field_simp
    ring
  refine ⟨y, hyx.ge, hyz.ge, ?_⟩
  have hyy : sqn y = energy b γ := by
    calc
      _ = ip y (A • x + B • z) := rfl
      _ = A * 1 + B * γ := by rw [ip_add_right, ip_smul_right, ip_smul_right, hyx, hyz]
      _ = _ := by unfold energy A B; ring
  exact hyy.trans_le (energy_mono hd hd' hb hlo (le_of_not_ge h) hhi (le_of_not_ge h'))

theorem cap_pair {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J] [DecidableEq ι]
    {x z : Vec ι} (hx : sqn x = 1) (hz : sqn z = 1)
    {a γ u C M : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hlo : a ≤ γ)
    (hhi : a*γ ≤ 1) (hb : a ≤ ip x z) (hu : 0 ≤ u)
    (hC : 4 ≤ C) (hC' : 4 ≤ C*γ)
    (hM : 0 < M) (hsize : (u+C)^2 * energy a γ ≤ M^2)
    (hJ : M^4 ≤ 4 * (Fintype.card J : ℝ)) :
    exp (-(M^2/2)-4*M-2) ≤
      mass (fun s : J → ι → Bool => hit centre x u s ∧ hit centre z (γ*u) s) := by
  obtain ⟨y, hyx, hyz, hyy⟩ := cap_witness hx hz ha ha1 hlo hhi hb
  have h : 0 ≤ u+C := by linarith
  refine joint_signs (y := (u+C) • y) hx hz hM ?_ ?_ ?_ hJ
  · rw [sqn_smul]
    exact (mul_le_mul_of_nonneg_left hyy (sq_nonneg _)).trans hsize
  · rw [ip_smul_left]
    nlinarith [mul_le_mul_of_nonneg_left hyx h]
  · rw [ip_smul_left]
    nlinarith [mul_le_mul_of_nonneg_left hyz h]

end DetANN
