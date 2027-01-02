import DetANN.Peeling

/-!
Radius steps on an integer grid. R denotes the squared radius in this file.
All arguments work on indexed data, so coincident data points pose no problem.
-/
noncomputable section
open Real Finset
open scoped Classical
namespace DetANN

variable {ι X : Type*} [Fintype ι]

def OnSphere (P : X → Vec ι) (S : Finset X) (p : Vec ι) (R : ℝ) :=
  ∀ i ∈ S, sqn (P i-p) = R

def AtAngle (P : X → Vec ι) (p : Vec ι) (τ : ℝ) (i j : X) :=
  τ ≤ ip (unit (P i-p)) (unit (P j-p))

def distCount (D U : ℕ) := D * (2*U)^2 + 1

theorem grid_distance {U : ℕ} {x y : Vec ι} (hx : OnGrid U x) (hy : OnGrid U y) :
    ∃ k : Fin (distCount (Fintype.card ι) U), sqn (x-y) = k.val := by
  choose v hv he using hx
  choose w hw hf using hy
  let d (i : ι) := (v i - w i).natAbs
  have hd (i : ι) : d i ≤ 2*U := by
    have hu : (d i:ℤ) ≤ 2*U := by
      unfold d
      rw [Int.natCast_natAbs, abs_le]
      have h₁ := abs_le.mp (hv i)
      have h₂ := abs_le.mp (hw i)
      omega
    exact_mod_cast hu
  have hsum : ∑ i, d i ^ 2 ≤ Fintype.card ι * (2*U)^2 := by
    simpa using sum_le_sum (s := (univ : Finset ι)) (fun i _ => Nat.pow_le_pow_left (hd i) 2)
  refine ⟨⟨∑ i, d i ^ 2, Nat.lt_succ_of_le hsum⟩, ?_⟩
  rw [sqn_eq, Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [Pi.sub_apply, he, hf, Nat.cast_pow]
  unfold d
  rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, sq_abs]

theorem grid_separated {U : ℕ} {x y : Vec ι} (hx : OnGrid U x) (hy : OnGrid U y)
    (h : sqn (x-y) < 1) : x = y := by
  obtain ⟨k,hk⟩ := grid_distance hx hy
  have he : k.val < 1 := by exact_mod_cast hk.symm.trans_lt h
  have hz : k.val = 0 := by omega
  apply sub_eq_zero.mp
  apply (sqn_zero_iff _).mp
  simp [hk,hz]

theorem small_sphere {P : X → Vec ι} {S : Finset X} {p : Vec ι} {R : ℝ} {U : ℕ}
    (h : OnSphere P S p R) (hg : ∀ i, OnGrid U (P i)) (hr : R < 1/4) :
    ∀ a ∈ S, ∀ b ∈ S, P a = P b := by
  intro a ha b hb
  apply grid_separated (hg a) (hg b)
  rw [delta_sub (P a) (P b) p, sqn_sub, h _ ha, h _ hb]
  have h₁ := sqn_nonneg ((P a-p)+(P b-p))
  rw [sqn_add, h _ ha, h _ hb] at h₁
  linarith

def radiusRatio (τ : ℝ) := 1 - (τ/2)^2

theorem radiusRatio_pos {τ : ℝ} (ht : 0 ≤ τ) (hs : τ ≤ 1) :
    0 < radiusRatio τ := by unfold radiusRatio; nlinarith

theorem spherical_ip {x y p : Vec ι} {R d : ℝ} (hR : 0 < R)
    (hx : sqn (x-p) = R) (hy : sqn (y-p) = R) (hd : sqn (x-y) = d) :
    ip (unit (x-p)) (unit (y-p)) = 1-d/(2*R) := by
  rw [ip_unit, hx, hy, ← sq, sq_sqrt hR.le]
  rw [delta_sub x y p, sqn_sub, hx, hy] at hd
  field_simp
  linarith

theorem subsphere {x y p : Vec ι} {R θ : ℝ} (hR : 0 < R)
    (hx : sqn (x-p) = R) (hy : sqn (y-p) = R)
    (hθ : ip (unit (x-p)) (unit (y-p)) = θ) :
    sqn (y - (p + θ • (x-p))) = R * (1-θ^2) := by
  rw [ip_unit, hx, hy, ← sq, sq_sqrt hR.le, div_eq_iff hR.ne'] at hθ
  rw [← sub_sub, sqn_sub, hy, ip_smul_right, ip_comm, hθ, sqn_smul, hx]
  ring

def smaller (P : X → Vec ι) (T : Finset X) (R τ : ℝ) :=
  ∃ (p' : Vec ι) (R' : ℝ), OnSphere P T p' R' ∧ R' ≤ R * radiusRatio τ

/-- All members of one angular cap at the same squared distance to its pivot
fit a single smaller sphere. The angle may be one. -/
theorem one_class {P : X → Vec ι} {S T : Finset X} {x : X} {p : Vec ι} {R d τ : ℝ}
    (h : OnSphere P S p R) (hR : 0 < R) (hx : x ∈ S) (ht : 0 ≤ τ)
    (hclass : ∀ i ∈ T, i ∈ S ∧ AtAngle P p (τ/2) x i ∧ sqn (P x - P i) = d)
    (hT : T.Nonempty) : smaller P T R τ := by
  let θ := 1-d/(2*R)
  have he (i : X) (hi : i ∈ T) : ip (unit (P x-p)) (unit (P i-p)) = θ :=
    spherical_ip hR (h _ hx) (h _ (hclass i hi).1) (hclass i hi).2.2
  obtain ⟨j,hj⟩ := hT
  have hθ : τ/2 ≤ θ := le_trans (hclass j hj).2.1 (he j hj).le
  refine ⟨p + θ • (P x-p), R*(1-θ^2), ?_, ?_⟩
  · intro i hi
    exact subsphere hR (h _ hx) (h _ (hclass i hi).1) (he i hi)
  · exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (pow_le_pow_left₀ (by linarith) hθ 2) 1) hR.le

abbrev RadiusSlot (B D U : ℕ) := Fin B × Fin (distCount D U)

def radialLists (P : X → Vec ι) (S : Finset X) (p : Vec ι) (τ : ℝ)
    {B : ℕ} (U : ℕ) (f : Fin B → Option X)
    (i : RadiusSlot B (Fintype.card ι) U) : Finset X :=
  S.filter fun a =>
    ∃ x, f i.1 = some x ∧ AtAngle P p (τ/2) x a ∧ sqn (P x-P a) = i.2.val

/-- A witness for the radius lists consists of the entire removal
history and its placement in the pivot slots. -/
def RadialPlan (P : X → Vec ι) (p : Vec ι) (τ : ℝ) (S T : Finset X)
    {B U : ℕ} (L : RadiusSlot B (Fintype.card ι) U → Finset X) :=
  ∃ (G : Finset X) (f : Fin B → Option X),
    PeelTrace (AtAngle P p τ) (AtAngle P p (τ/2)) (S.card/B) (4*S.card/B) S T G ∧
    (∀ x ∈ G, ∃ i, f i = some x) ∧ (∀ i x, f i = some x → x ∈ G) ∧
    L = radialLists P S p τ U f

/-- Divide the caps into boundedly many radius children. All residual
degrees are still measured relative to the population before peeling. -/
theorem radius_children {P : X → Vec ι} {S : Finset X} {p : Vec ι}
    {B U : ℕ} {R τ : ℝ}
    (h : OnSphere P S p R) (hR : 0 < R) (hne : S.Nonempty)
    (hg : ∀ i, OnGrid U (P i)) (hB : 0 < B) (ht : 0 ≤ τ) :
    ∃ (T : Finset X) (L : RadiusSlot B (Fintype.card ι) U → Finset X),
      RadialPlan P p τ S T L ∧ T ⊆ S ∧
      (∀ a ∈ S, a ∈ T ∨ ∃ i, a ∈ L i) ∧ (∀ i, L i ⊆ S) ∧
      (∀ i, (L i).Nonempty → smaller P (L i) R τ) ∧
      ∀ a ∈ T, ((neighbors (AtAngle P p τ) T a).card:ℝ) < 4 * (S.card:ℝ) / B := by
  have hm (a b : X) : AtAngle P p τ a b → AtAngle P p (τ/2) a b :=
    fun h => le_trans (by linarith : τ/2 ≤ τ) h
  obtain ⟨T,G,trace,hT,hG,hn,hc,hr⟩ := peel hm hB S hne
  obtain ⟨f,hf,hg'⟩ := slots G hn
  let L := radialLists P S p τ U f
  refine ⟨T,L,⟨G,f,trace,hf,hg',rfl⟩,hT,?_,fun _ => filter_subset _ _,?_,hr⟩
  · intro a ha
    rcases hc a ha with hx | ⟨x,hx,hxa⟩
    · exact Or.inl hx
    obtain ⟨i,hi⟩ := hf x hx
    obtain ⟨k,hk⟩ := grid_distance (hg x) (hg a)
    exact Or.inr ⟨(i,k),mem_filter.mpr ⟨ha,x,hi,hxa,hk⟩⟩
  · intro i hi
    obtain ⟨a,ha⟩ := hi
    obtain ⟨x,hx,_⟩ := (mem_filter.mp ha).2
    refine one_class (d := i.2.val) h hR (hG (hg' _ x hx)) ht ?_ ⟨a,ha⟩
    intro b hb
    obtain ⟨hb',y,hy,hyb⟩ := mem_filter.mp hb
    have he := Option.some.inj (hy.symm.trans hx)
    subst y
    exact ⟨hb',hyb⟩

end DetANN
