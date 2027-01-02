import DetANN.Level

/-!
The finite dictionary for a bounded integer cube. The centre of the sphere
may be any real vector. It is subtracted *after* encoding the integer part.
-/
noncomputable section
open Real Finset
open scoped Classical
namespace DetANN

variable {ι : Type*} [Fintype ι]

def OnGrid (U : ℕ) (x : Vec ι) := ∀ i, ∃ z : ℤ, |z| ≤ U ∧ x i = z

def directions (U : ℕ) (p : Vec ι) (v : Vec ι) :=
  ∃ x, OnGrid U x ∧ v = unit (x-p)

omit [Fintype ι] in
theorem boolean_grid (x : ι → Bool) : OnGrid 1 (embed x) := by
  intro i
  cases h : x i
  · exact ⟨0, by norm_num, by simp [embed, h]⟩
  · exact ⟨1, by norm_num, by simp [embed, h]⟩

abbrev Symbol (a : ℕ) := Fin (2*a+1)

def readSymbol {a : ℕ} (u : Symbol a) : ℝ := (u.val:ℝ) - a

theorem encode_int {a : ℕ} {z : ℤ} (hz : |z| ≤ a) :
    ∃ i : Symbol a, readSymbol i = z := by
  rw [abs_le] at hz
  let i : Symbol a := ⟨(z + a).toNat, by omega⟩
  have he : (i.val:ℤ) - a = z := by dsimp [i]; omega
  exact ⟨i, by unfold readSymbol; exact_mod_cast he⟩

theorem grid_sum {U : ℕ} {x : Vec ι} (hx : OnGrid U x) (t : ι → Bool) :
    ∃ i : Symbol (Fintype.card ι * U), readSymbol i = ip (signs t) x := by
  choose z hz hxz using hx
  let f (i : ι) : ℤ := if t i then z i else -z i
  have he : (↑(∑ i, f i) : ℝ) = ip (signs t) x := by
    rw [Int.cast_sum, ip]
    apply sum_congr rfl
    intro i _
    cases h : t i <;> simp [signs, bitSign, f, h, hxz]
  have hl : |∑ i, f i| ≤ ((Fintype.card ι * U : ℕ):ℤ) := by
    calc
      _ ≤ ∑ i, |f i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, (U:ℤ) := by
        apply sum_le_sum
        intro i _
        cases h : t i <;> simpa [f, h] using hz i
      _ = _ := by simp
  obtain ⟨i,hi⟩ := encode_int hl
  exact ⟨i,hi.trans he⟩

namespace Scale

variable (s : Scale)

abbrev Keys (D U : ℕ) := Fin s.b → Symbol (D*U)

theorem keys_card (D U : ℕ) :
    Fintype.card (s.Keys D U) = (2*(D*U)+1)^s.b := by
  simp [Keys, Symbol]

def raw (U : ℕ) (p : Vec ι) (A : s.Map ι) (key : s.Keys (Fintype.card ι) U) :
    Vec (Fin s.b) :=
  fun i => readSymbol (key i) - ip (signs (A i)) p

/-- Fill unused slots with a fixed unit vector. -/
def gridBook (U : ℕ) (p : Vec ι) (A : s.Map ι) (key : s.Keys (Fintype.card ι) U) :=
  let v := s.raw U p A key
  if 0 < sqn v then unit v else unit (fun _ : Fin s.b => 1)

theorem grid_dictionary (hb : 0 < s.b) (U : ℕ) (p : Vec ι) (A : s.Map ι) :
    s.Dictionary (directions U p) A (s.gridBook U p A) := by
  have hpos : 0 < (Fintype.card (Fin s.b) : ℝ) := by simpa using hb
  have hfill : 0 < sqn (fun _ : Fin s.b => 1) := by simpa [sqn, ip] using hpos
  constructor
  · intro key
    unfold gridBook
    dsimp only
    split
    · exact sqn_unit (by assumption)
    · exact sqn_unit hfill
  · rintro _ ⟨x,hx,rfl⟩ hn
    choose key hk using fun i => grid_sum hx (A i)
    let r := (√(Fintype.card (Fin s.b):ℝ))⁻¹
    have hr : 0 < r := by unfold r; positivity
    have he : project A (x-p) = r • s.raw U p A key := by
      funext i
      simp only [project, ip_sub_right, Pi.smul_apply, smul_eq_mul, raw, hk,
        r, div_eq_mul_inv, mul_comm]
    have hn' : 0 < sqn (s.raw U p A key) := by
      apply sqn_pos
      intro hzero
      rw [unit, project_smul, he, hzero] at hn
      simp [sqn] at hn
    refine ⟨key, ?_⟩
    rw [normalize_project, he, unit_scale hr]
    simp [gridBook, hn']

/-- The finite grid supplies the dictionary, including all possible queries.
Only a count of originally correlated pairs is required of the data. -/
theorem grid_level [DecidableEq ι] {X : Type*} [Fintype X] [Nonempty X]
    {U : ℕ} (p : Vec ι) (x : X → Vec ι)
    (hs : s.Valid (Fintype.card ι) ((2*(Fintype.card ι*U)+1)^s.b))
    (hg : ∀ i, OnGrid U (x i)) (hx : ∀ i, 0 < sqn (x i - p))
    (hp : pairs (corr (fun i => unit (x i-p)) s.τ) ≤ s.sparse) :
    let z := fun i => unit (x i-p)
    ∃ f : s.Plan ι, s.Built z (s.gridBook U p) f ∧ s.Level (directions U p) z f := by
  intro z
  have hs' : s.Valid (Fintype.card ι) (Fintype.card (s.Keys (Fintype.card ι) U)) := by
    rwa [keys_card]
  exact s.filter_level hs' (s.grid_dictionary hs.dim U p)
    (fun i => sqn_unit (hx i)) (fun i => ⟨x i, hg i, rfl⟩) hp

end Scale
end DetANN
