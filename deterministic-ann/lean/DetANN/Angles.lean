import DetANN.Projection
import DetANN.Deletion

/-!
Projecting a given pair costs three norm tests. Counting bad data pairs
on a fixed map uses two norm tests and one direct bilinear test.
-/
noncomputable section
open Real Finset
open scoped Classical
namespace DetANN

variable {ι K M X : Type*} [Fintype ι] [Fintype K] [Fintype M] [Fintype X]

theorem mass_or_le (P Q : X → Prop) :
    mass (fun i => P i ∨ Q i) ≤ mass P + mass Q := by
  unfold mass
  rw [← mean_add]
  apply mean_mono
  intro i
  by_cases h : P i
  · simpa [h] using mark_nonneg (Q i)
  · simp [h]

theorem sqn_unit_le (x : Vec ι) : sqn (unit x) ≤ 1 := by
  by_cases h : x = 0
  · simp [unit, h, sqn]
  · exact (sqn_unit (sqn_pos h)).le

theorem unit_scale {c : ℝ} (hc : 0 < c) (x : Vec ι) :
    unit (c • x) = unit x := by
  rw [unit, unit, sqn_smul, sqrt_mul (sq_nonneg _), sqrt_sq hc.le, mul_inv_rev,
    smul_smul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

@[simp] theorem project_zero (A : Mat K ι) : project A 0 = 0 := by
  funext i
  simp [project]

theorem normalize_project (A : Mat K ι) (x : Vec ι) :
    unit (project A (unit x)) = unit (project A x) := by
  by_cases h : x = 0
  · simp [unit, h, sqn]
  · have hx := sqn_pos h
    exact (congrArg unit (project_smul A _ _)).trans (unit_scale (by positivity) _)

theorem sqErr_unit {x : Vec ι} (hx : 0 < sqn x) (A : Mat K ι) :
    sqErr (unit x) A = sqErr x A / sqn x := by
  rw [sqErr, sqn_unit hx, unit, project_smul, sqn_smul, inv_pow, sq_sqrt hx.le, sqErr]
  field_simp

variable {δ ε : ℝ} {x : X → Vec ι} {F : Maps M K ι}

theorem Guarantees.relative (hf : Guarantees F x δ ε) (z : Vec ι) :
    mass (fun j => δ * sqn z < |sqErr z (F j)|) ≤ 1/100 := by
  by_cases h : z = 0
  · norm_num [h, sqErr, sqn, mass, mark, mean]
  have hz := sqn_pos h
  apply le_trans _ (hf.uniform (unit z) (sqn_unit hz))
  apply mass_mono
  intro j hj
  rw [distorted, sqErr_unit hz, abs_div, abs_of_pos hz, lt_div_iff₀ hz]
  exact hj

theorem Guarantees.three [Nonempty M] (hf : Guarantees F x δ ε)
    {v w : Vec ι} (hv : sqn v = 1) (hw : sqn w = 1) :
    ∃ j, |sqErr v (F j)| ≤ δ ∧ |sqErr w (F j)| ≤ δ ∧
      |sqErr (v-w) (F j)| ≤ δ * sqn (v-w) := by
  let P (j : M) := distorted δ v (F j)
  let Q (j : M) := distorted δ w (F j)
  let R (j : M) := δ * sqn (v-w) < |sqErr (v-w) (F j)|
  have h : mass (fun j => P j ∨ Q j ∨ R j) ≤ 1/100 + (1/100 + 1/100) :=
    (mass_or_le P _).trans (add_le_add (hf.uniform v hv)
      ((mass_or_le Q R).trans (add_le_add (hf.uniform w hw) (hf.relative _))))
  by_contra! hno
  have he (j : M) : mark (P j ∨ Q j ∨ R j) = 1 := by
    apply mark_of_true
    by_cases hp : P j
    · exact Or.inl hp
    by_cases hq : Q j
    · exact Or.inr (Or.inl hq)
    exact Or.inr (Or.inr (hno j (le_of_not_gt hp) (le_of_not_gt hq)))
  unfold mass at h
  simp_rw [he, mean_const] at h
  norm_num at h

theorem good_norm {v : Vec ι} {A : Mat K ι} (hv : sqn v = 1) (hd : δ ≤ 1/5)
    (h : |sqErr v A| ≤ δ) : 0 < sqn (project A v) := by
  rw [sqErr, hv, abs_le] at h
  linarith

theorem polarization {v w : Vec ι} {A : Mat K ι} (hδ : 0 < δ)
    (hv : sqn v = 1) (hw : sqn w = 1)
    (h₁ : |sqErr v A| ≤ δ) (h₂ : |sqErr w A| ≤ δ)
    (h₃ : |sqErr (v-w) A| ≤ δ * sqn (v-w)) :
    |ipError v w A| ≤ 3*δ := by
  have hc := (abs_le.mp (abs_ip_le_one hv hw)).1
  have hl : sqn (v-w) ≤ 4 := by rw [sqn_sub, hv, hw]; linarith
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left hl hδ.le)
  rw [sqErr, project_sub, sqn_sub, sqn_sub, abs_le] at h₄
  rw [sqErr, abs_le] at h₁ h₂
  rw [ipError, abs_le]
  constructor <;> linarith

/-- Normalization changes the projected product by at most another δ. -/
theorem normalize_error {v w : Vec ι} {A : Mat K ι} (hd : δ ≤ 1/5)
    (hv : sqn v = 1) (hw : sqn w = 1)
    (h₁ : |sqErr v A| ≤ δ) (h₂ : |sqErr w A| ≤ δ)
    (h₃ : |ipError v w A| ≤ 3*δ) :
    |ip (unit (project A v)) (unit (project A w)) - ip v w| ≤ 5*δ := by
  have hn := good_norm hv hd h₁
  have hn' := good_norm hw hd h₂
  have hc := abs_ip_le_one (sqn_unit hn) (sqn_unit hn')
  rw [sqErr, hv, abs_le] at h₁
  rw [sqErr, hw, abs_le] at h₂
  let r := √(sqn (project A v)) * √(sqn (project A w))
  have hr : 0 < r := by unfold r; positivity
  have hr' : r^2 = sqn (project A v) * sqn (project A w) := by
    unfold r
    rw [mul_pow, sq_sqrt hn.le, sq_sqrt hn'.le]
  have hl : (1-δ)^2 ≤ r^2 := by
    rw [hr', sq]
    exact mul_le_mul (by linarith) (by linarith) (by linarith) hn.le
  have hu : r^2 ≤ (1+δ)^2 := by
    rw [hr', sq]
    exact mul_le_mul (by linarith) (by linarith) hn'.le (by linarith)
  have he : |1-r| ≤ δ := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  let t := ip (unit (project A v)) (unit (project A w))
  have hid : t * r = ip (project A v) (project A w) := by
    unfold t
    rw [ip_unit]
    exact div_mul_cancel₀ _ hr.ne'
  have ht : |t * (1-r)| ≤ δ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans he
  rw [mul_sub, mul_one, hid, abs_le] at ht
  rw [ipError, abs_le] at h₃
  change |t - ip v w| ≤ _
  rw [abs_le]
  constructor <;> linarith

theorem Guarantees.good_angle [Nonempty M] (hf : Guarantees F x δ ε)
    (hδ : 0 < δ) (hd : δ ≤ 1/5)
    {v w : Vec ι} (hv : sqn v = 1) (hw : sqn w = 1) :
    ∃ j, 0 < sqn (project (F j) v) ∧ 0 < sqn (project (F j) w) ∧
      |ip (unit (project (F j) v)) (unit (project (F j) w)) - ip v w| ≤ 5*δ := by
  obtain ⟨j,h₁,h₂,h₃⟩ := hf.three hv hw
  exact ⟨j, good_norm hv hd h₁, good_norm hw hd h₂,
    normalize_error hd hv hw h₁ h₂ (polarization hδ hv hw h₁ h₂ h₃)⟩

def images (A : Mat K ι) (x : X → Vec ι) (i : X) := unit (project A (x i))

theorem Guarantees.pair_count [Nonempty X] (hf : Guarantees F x δ ε)
    (hδ : 0 < δ) (hd : δ ≤ 1/5) (hx : ∀ i, sqn (x i) = 1)
    (j : M) {τ ξ : ℝ} (hξ : τ + 5*δ ≤ ξ) :
    pairs (corr (images (F j) x) ξ) ≤ pairs (corr x τ) + 3*ε := by
  let A := F j
  let P (t : X × X) := corr x τ t.1 t.2
  let Q (i : X) := distorted δ (x i) A
  let R (t : X × X) := δ < |ipError (x t.1) (x t.2) A|
  have hQ : mass Q ≤ ε := hf.norms j
  have hl : mass (fun t : X × X => Q t.1) ≤ ε := by
    simpa only [mass, mean_prod_type, mean_const] using show mass Q ≤ ε from hQ
  have hr : mass (fun t : X × X => Q t.2) ≤ ε := by
    unfold mass
    rw [mean_prod_type]
    simpa only [mean_const] using hQ
  have hc : mass R ≤ ε := hf.cross j
  calc
    _ ≤ mass (fun t : X × X => P t ∨ Q t.1 ∨ Q t.2 ∨ R t) := by
      apply mass_mono
      intro t ht
      by_contra! h
      have ha := normalize_error hd (hx t.1) (hx t.2)
        (le_of_not_gt h.2.1) (le_of_not_gt h.2.2.1)
        ((le_of_not_gt h.2.2.2).trans (by linarith : δ ≤ 3*δ))
      have hb : ip (x t.1) (x t.2) ≤ τ := le_of_not_gt h.1
      have hf' : ξ < ip (unit (project A (x t.1))) (unit (project A (x t.2))) := ht
      linarith [(abs_le.mp ha).2]
    _ ≤ mass P + (ε + (ε + ε)) :=
      (mass_or_le P _).trans (add_le_add le_rfl ((mass_or_le _ _).trans
        (add_le_add hl ((mass_or_le _ _).trans (add_le_add hr hc)))))
    _ = _ := by change pairs (corr x τ) + _ = _; ring

end DetANN
