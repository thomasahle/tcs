import DetANN.Angles
import DetANN.CapTable

/-!
A level uses all the projection maps. Each has a table of sign tapes.
Only points in live caps are sent to a child, and a zero image is skipped.
-/
noncomputable section
open Real Finset
open scoped Classical
namespace DetANN

/-- Count the children of an index, including any repeated draws. -/
def branches {I : Type*} [Fintype I] (P : I → Prop) : ℕ := (univ.filter P).card

theorem branches_eq {A : Type*} [Fintype A] (Q : A → Prop) :
    branches Q = ∑ a, if Q a then 1 else 0 := by simp [branches]

theorem branches_product {I J : Type*} [Fintype I] [Fintype J] {k : ℕ}
    (P : I × J → Prop) (h : ∀ i, branches (fun j => P (i,j)) ≤ k) :
    branches P ≤ Fintype.card I * k := by
  rw [branches_eq, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _ : I, k := by
      apply sum_le_sum
      intro i _
      simpa only [branches_eq] using h i
    _ = _ := by simp

/-- Projected dimension, maps, moment order, sign repeats, tuple size, draws,
degree caps, and the real parameters in the finite inequalities. -/
structure Scale where
  b : ℕ
  maps : ℕ
  p : ℕ
  j : ℕ
  k : ℕ
  draws : ℕ
  ku : ℕ
  kq : ℕ
  δ : ℝ
  ε : ℝ
  τ : ℝ
  sparse : ℝ
  u : ℝ
  a : ℝ
  γ : ℝ
  ξ : ℝ
  shrink : ℝ
  margin : ℝ
  radius : ℝ
  prob : ℝ
  logSize : ℝ

namespace Scale

variable (s : Scale)

abbrev Map (ι : Type*) := Mat (Fin s.b) ι
abbrev Outcome := Tape s.j (Fin s.b)
abbrev Table := Fin s.draws → s.Outcome
abbrev Index := Fin s.maps × Fin s.draws

structure Plan (ι : Type*) where
  bits : Bits (Fin s.maps) (Fin s.b) ι
  tapes : Fin s.maps → s.Table

structure Valid (D H : ℕ) : Prop where
  dim : 0 < s.b
  count : 0 < s.maps
  proj : ProjectionParams D s.b s.maps s.p s.δ s.ε
  cap : CapParams s.j s.k H s.draws s.ku s.kq s.u s.a s.γ s.ξ s.shrink
    s.margin s.radius s.prob s.logSize
  tol : s.τ + 5*s.δ ≤ s.ξ
  few : (s.k:ℝ)^2 * (s.sparse + 3*s.ε) ≤ s.shrink^2/2

variable {ι X V : Type*} [Fintype ι] [Fintype X]

/-- Every nonzero projected direction in the domain occurs in this list. -/
structure Dictionary (U : Vec ι → Prop) (A : s.Map ι) (d : V → Vec (Fin s.b)) : Prop where
  norm (i : V) : sqn (d i) = 1
  find (v : Vec ι) : U v → 0 < sqn (project A v) → ∃ i, d i = unit (project A v)

def live (A : s.Map ι) (x : X → Vec ι) (v : Vec (Fin s.b)) (t : ℝ) (o : s.Outcome) :=
  liveHit centre (images A x) s.u s.shrink v t o

def test (A : s.Map ι) (x : X → Vec ι) (v : Vec ι) (t : ℝ) (o : s.Outcome) :=
  0 < sqn (project A v) ∧ s.live A x (unit (project A v)) t o

def projMap (f : s.Plan ι) (i : Fin s.maps) : s.Map ι := asMaps _ _ _ f.bits i

def route (f : s.Plan ι) (x : X → Vec ι) (v : Vec ι) (t : ℝ) (i : s.Index) :=
  s.test (s.projMap f i.1) x v t (f.tapes i.1 i.2)

def update (f : s.Plan ι) (x : X → Vec ι) (a : X) := s.route f x (x a) s.u
def query (f : s.Plan ι) (x : X → Vec ι) (v : Vec ι) := s.route f x v (s.γ*s.u)

structure Level (U : Vec ι → Prop) (x : X → Vec ι) (f : s.Plan ι) : Prop where
  cover (a : X) (v : Vec ι) : U v → sqn v = 1 → s.a + 5*s.δ ≤ ip (x a) v →
    ∃ i, s.update f x a i ∧ s.query f x v i
  updates (a : X) : branches (s.update f x a) ≤ s.maps * s.ku
  queries (v : Vec ι) : U v → branches (s.query f x v) ≤ s.maps * s.kq
  size (i : s.Index) : mass (fun a => s.update f x a i) ≤ s.shrink

variable [Fintype V]

def tapeCost (x : X → Vec ι) (A : s.Map ι) (d : V → Vec (Fin s.b)) (t : s.Table) :=
  objective (fun i => s.live A x (d i) s.u) (fun i => s.live A x (d i) (s.γ*s.u))
    (fun i j => s.a ≤ ip (d i) (d j)) s.ku s.kq t

/-- The selected bits and cap tapes have traces of minimizing conditional cost. -/
structure Built [DecidableEq ι] (x : X → Vec ι) (d : s.Map ι → V → Vec (Fin s.b))
    (f : s.Plan ι) : Prop where
  maps : Greedy (potential s.p s.δ s.ε x ∘ asMaps _ _ _) univ f.bits
  tables (i : Fin s.maps) : Greedy
    (s.tapeCost x (s.projMap f i) (d (s.projMap f i))) univ (f.tapes i)

structure Block (A : s.Map ι) (U : Vec ι → Prop) (x : X → Vec ι) (t : s.Table) : Prop where
  cover (a : X) (v : Vec ι) : U v → 0 < sqn (project A (x a)) → 0 < sqn (project A v) →
    s.a ≤ ip (images A x a) (unit (project A v)) →
    ∃ l, s.test A x (x a) s.u (t l) ∧ s.test A x v (s.γ*s.u) (t l)
  updates (a : X) : branches (fun l => s.test A x (x a) s.u (t l)) ≤ s.ku
  queries (v : Vec ι) : U v → branches (fun l => s.test A x v (s.γ*s.u) (t l)) ≤ s.kq
  size (l : Fin s.draws) : mass (fun a => s.test A x (x a) s.u (t l)) ≤ s.shrink

omit [Fintype V] in
theorem test_degree {A : s.Map ι} {U : Vec ι → Prop} {d : V → Vec (Fin s.b)}
    (hd : s.Dictionary U A d) (x : X → Vec ι) {v : Vec ι} (hv : U v)
    {t : s.Table} {w : ℝ} {k : ℕ} (h : ∀ i, degree (s.live A x (d i) w) t < k) :
    branches (fun l => s.test A x v w (t l)) ≤ k := by
  by_cases hn : 0 < sqn (project A v)
  · obtain ⟨i, hi⟩ := hd.find v hv hn
    have hh := h i
    rw [hi] at hh
    simpa only [branches, degree, test, hn, true_and] using hh.le
  · simp [branches, test, hn]

theorem block_of_greedy [Nonempty X] {A : s.Map ι} {U : Vec ι → Prop}
    {x : X → Vec ι} {d : V → Vec (Fin s.b)}
    (hs : s.Valid (Fintype.card ι) (Fintype.card V)) (hd : s.Dictionary U A d)
    (hu : ∀ i, U (x i)) (hp : pairs (corr (images A x) s.ξ) ≤ s.sparse + 3*s.ε)
    {t : s.Table} (hg : Greedy (s.tapeCost x A d) univ t) : s.Block A U x t := by
  have he := (mul_le_mul_of_nonneg_left hp (sq_nonneg (s.k:ℝ))).trans hs.few
  obtain ⟨hc,hl⟩ := cap_table_of_greedy hs.cap d hd.norm (images A x)
    (fun _ => sqn_unit_le _) he t hg
  constructor
  · intro a v hv h₁ h₂ hclose
    obtain ⟨i, hi⟩ := hd.find _ (hu a) h₁
    obtain ⟨j, hj⟩ := hd.find _ hv h₂
    have hab : s.a ≤ ip (d i) (d j) := by rw [hi, hj]; exact hclose
    obtain ⟨l, hli, hlj⟩ := hc.cover i j hab
    rw [hi] at hli
    rw [hj] at hlj
    exact ⟨l, ⟨h₁,hli⟩, h₂,hlj⟩
  · exact fun a => s.test_degree hd x (hu a) hc.updates
  · exact fun _ hv => s.test_degree hd x hv hc.queries
  · intro l
    exact (mass_mono (fun _ h => h.2)).trans (hl l)

theorem assemble {U : Vec ι → Prop} {x : X → Vec ι} {f : s.Plan ι} {H : ℕ}
    (hs : s.Valid (Fintype.card ι) H)
    (hx : ∀ i, sqn (x i) = 1)
    (hf : Guarantees (s.projMap f) x s.δ s.ε)
    (hb : ∀ i, s.Block (s.projMap f i) U x (f.tapes i)) :
    s.Level U x f := by
  haveI : Nonempty (Fin s.maps) := ⟨⟨0,hs.count⟩⟩
  constructor
  · intro a v hv hn hnear
    obtain ⟨i, h₁, h₂, h₃⟩ := hf.good_angle hs.proj.tol hs.proj.small (hx a) hn
    obtain ⟨l,hl⟩ := (hb i).cover a v hv h₁ h₂
      (by unfold images; linarith [(abs_le.mp h₃).1])
    exact ⟨(i,l),hl⟩
  · intro a
    simpa only [Fintype.card_fin] using
      branches_product (s.update f x a) (fun i => (hb i).updates a)
  · intro v hv
    simpa only [Fintype.card_fin] using
      branches_product (s.query f x v) (fun i => (hb i).queries v hv)
  · intro i
    exact (hb i.1).size i.2

theorem level_of_built [Nonempty X] [DecidableEq ι] {U : Vec ι → Prop}
    {x : X → Vec ι} {d : s.Map ι → V → Vec (Fin s.b)}
    (hs : s.Valid (Fintype.card ι) (Fintype.card V))
    (hd : ∀ A, s.Dictionary U A (d A))
    (hx : ∀ i, sqn (x i) = 1) (hu : ∀ i, U (x i))
    (hp : pairs (corr x s.τ) ≤ s.sparse)
    {f : s.Plan ι} (hb : s.Built x d f) : s.Level U x f := by
  haveI : Nonempty (Fin s.b) := ⟨⟨0,hs.dim⟩⟩
  haveI : Nonempty (Fin s.maps) := ⟨⟨0,hs.count⟩⟩
  have hparams : ProjectionParams (Fintype.card ι) (Fintype.card (Fin s.b))
      (Fintype.card (Fin s.maps)) s.p s.δ s.ε := by simpa using hs.proj
  have hf := projection_of_greedy hparams hx hb.maps
  have hpair (i : Fin s.maps) : pairs (corr (images (s.projMap f i) x) s.ξ) ≤ s.sparse + 3*s.ε :=
    (hf.pair_count hs.proj.tol hs.proj.small hx i hs.tol).trans (add_le_add_left hp _)
  exact s.assemble hs hx hf (fun i =>
    s.block_of_greedy hs (hd _) hu (hpair i) (hb.tables i))

/-- Construct an entire sparse level. The only pair count assumed here is
in the input geometry. The query domain may have arbitrary cardinality. -/
theorem filter_level [Nonempty X] [DecidableEq ι] {U : Vec ι → Prop}
    {x : X → Vec ι} {d : s.Map ι → V → Vec (Fin s.b)}
    (hs : s.Valid (Fintype.card ι) (Fintype.card V))
    (hd : ∀ A, s.Dictionary U A (d A))
    (hx : ∀ i, sqn (x i) = 1) (hu : ∀ i, U (x i))
    (hp : pairs (corr x s.τ) ≤ s.sparse) :
    ∃ f : s.Plan ι, s.Built x d f ∧ s.Level U x f := by
  obtain ⟨bits,hbits⟩ := exists_greedy
    (potential s.p s.δ s.ε x ∘ asMaps (Fin s.maps) (Fin s.b) ι) univ
  let F := asMaps (Fin s.maps) (Fin s.b) ι bits
  choose tapes hg using fun i => exists_greedy (s.tapeCost x (F i) (d (F i))) univ
  let f : s.Plan ι := ⟨bits,tapes⟩
  have hb : s.Built x d f := ⟨hbits,hg⟩
  exact ⟨f,hb,s.level_of_built hs hd hx hu hp hb⟩

end Scale
end DetANN
