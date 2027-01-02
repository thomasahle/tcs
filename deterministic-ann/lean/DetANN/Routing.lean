import DetANN.Spheres

/-!
Query decisions use only the sphere centre, selected sign tapes,
projection bits and one precomputed live bit per selected cap.
-/
noncomputable section
open Real Finset
open scoped Classical
namespace DetANN

variable {ι X I : Type*} [Fintype ι]

theorem branches_option [Fintype I] (P : Option I → Prop) {k : ℕ}
    (h : branches (fun i => P (some i)) ≤ k) :
    branches P ≤ 1+k := by
  rw [branches_eq, Fintype.sum_option]
  rw [branches_eq] at h
  exact add_le_add (by split <;> omega) h

theorem branches_empty [Fintype I] (P : I → Prop)
    (h : ∀ i, ¬ P i) : branches P = 0 := by
  simp [branches, h]

def fromSubset (T : Finset X) (P : ↥T → Prop) : Finset X :=
  (univ.filter P).image Subtype.val

theorem fromSubset_sub (T : Finset X) (P : ↥T → Prop) : fromSubset T P ⊆ T := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact j.property

theorem fromSubset_mem {T : Finset X} (P : ↥T → Prop) (a : ↥T) :
    a.val ∈ fromSubset T P ↔ P a := by
  constructor
  · intro h
    obtain ⟨j,hj,hje⟩ := mem_image.mp h
    rwa [← (Subtype.ext hje : j = a), ← show j ∈ univ.filter P ↔ P j by simp]
  · intro ha
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩

theorem fromSubset_card {T : Finset X} (hT : T.Nonempty)
    {P : ↥T → Prop} {r : ℝ} (h : mass P ≤ r) :
    ((fromSubset T P).card:ℝ) ≤ r*T.card := by
  have ht : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr hT
  rw [mass_eq_count, Fintype.card_coe, div_le_iff₀ ht] at h
  rw [fromSubset, card_image_of_injective _ Subtype.val_injective]
  exact h

namespace Scale

/-- Only one of these two modes is used at a given node. -/
inductive Rule (s : Scale) (ι : Type*) where
  | direct
  | caps (p : Vec ι) (f : s.Plan ι) (live : s.Index → Bool)

variable (s : Scale)

def enter (rule : s.Rule ι) (q : Vec ι) (i : Option s.Index) : Prop :=
  match rule, i with
  | .direct, none => True
  | .caps p f live, some j =>
    let v := project (s.projMap f j.1) (unit (q-p))
    live j = true ∧ 0 < sqn v ∧ hit centre (unit v) (s.γ*s.u) (f.tapes j.1 j.2)
  | _, _ => False

def cached [Fintype X] (p : Vec ι) (f : s.Plan ι) (z : X → Vec ι) : s.Rule ι :=
  .caps p f fun i =>
    decide (¬ deleted centre (images (s.projMap f i.1) z) s.u s.shrink (f.tapes i.1 i.2))

theorem enter_cached [Fintype X] (p : Vec ι) (f : s.Plan ι) (z : X → Vec ι)
    (q : Vec ι) (i : s.Index) :
    s.enter (s.cached p f z) q (some i) ↔ s.query f z (unit (q-p)) i := by
  simp only [enter, cached, decide_eq_true_eq, query, route, test, live, liveHit]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1⟩,fun h => ⟨h.2.2,h.1,h.2.1⟩⟩

/-- Bounds for the node split. B is the number of pivot slots. -/
structure TreeParams (D U B l : ℕ) (σ c : ℝ) : Prop where
  level : s.Valid D ((2*(D*U)+1)^s.b)
  reps : s.RepParams l σ c
  slots_pos : 0 < B
  tol : s.τ ≤ 1
  shrink : s.shrink < 1
  sparse : 0 ≤ s.sparse
  enough : 4 ≤ (B:ℝ)*s.sparse*s.shrink

def dataBranch := 1 + s.maps*s.ku
def queryBranch := 1 + s.maps*s.kq

/-- Complete specification for the size children of a node. S is the
original population and T is the list after peeling. -/
structure SizeSplit (U l : ℕ) (c : ℝ) (P : X → Vec ι) (S T : Finset X)
    (tests : Finset X) (rule : s.Rule ι) (L : Option s.Index → Finset X) : Prop where
  check_sub : tests ⊆ T
  check_count : tests.card ≤ l
  sub (i : Option s.Index) : L i ⊆ T
  size (i : Option s.Index) : ((L i).card:ℝ) ≤ s.shrink*S.card
  data (a : X) : branches (fun i => a ∈ L i) ≤ s.dataBranch
  query (q : Vec ι) : OnGrid U q → branches (s.enter rule q) ≤ s.queryBranch
  cover (q : Vec ι) : OnGrid U q → ∀ r : ℝ, ∀ a ∈ T, sqn (P a-q) ≤ r →
    (∃ j ∈ tests, sqn (P j-q) ≤ c*r) ∨ ∃ i, s.enter rule q i ∧ a ∈ L i

def directLists (T : Finset X) : Option s.Index → Finset X
  | none => T
  | some _ => ∅

def capLists (T : Finset X) (z : ↥T → Vec ι) (f : s.Plan ι) : Option s.Index → Finset X
  | none => ∅
  | some i => fromSubset T (fun a => s.update f z a i)

/-- The actual origin of the size lists. A cap node carries witnesses
for every conditional minimization, the live bits and a clean tuple of
representatives. The witnesses belong to the proof, not to the stored rule. -/
inductive SizePlan [DecidableEq ι] (U l : ℕ) (P : X → Vec ι) (p : Vec ι) (T : Finset X) :
    Finset X → s.Rule ι → (Option s.Index → Finset X) → Prop
  | direct : SizePlan U l P p T ∅ .direct (s.directLists T)
  | caps (f : s.Plan ι) (t : Fin l → ↥T)
      (trace : s.Built (fun i : ↥T => unit (P i.val-p)) (s.gridBook U p) f)
      (reps : clean (corr (fun i : ↥T => unit (P i.val-p)) s.τ) t) :
      SizePlan U l P p T (univ.image (fun i => (t i).val))
        (s.cached p f (fun i : ↥T => unit (P i.val-p)))
        (s.capLists T (fun i : ↥T => unit (P i.val-p)) f)

theorem direct_split [DecidableEq ι] {U l : ℕ} {c : ℝ}
    (P : X → Vec ι) (p : Vec ι) {S T : Finset X}
    (ht : (T.card:ℝ) ≤ s.shrink*S.card) :
    s.SizePlan U l P p T ∅ .direct (s.directLists T) ∧
      s.SizeSplit U l c P S T ∅ .direct (s.directLists T) := by
  refine ⟨.direct, empty_subset _,by simp,?_,?_,?_,?_,?_⟩
  · intro i
    cases i <;> simp [directLists]
  · intro i
    cases i with
    | none => exact ht
    | some i => simpa [directLists] using (Nat.cast_nonneg (α := ℝ) T.card).trans ht
  · intro a
    apply branches_option
    simp [branches, directLists]
  · intro q _
    apply branches_option
    simp [branches, enter]
  · exact fun q _ r a ha _ => Or.inr ⟨none, trivial, ha⟩

theorem sparse_of_large {U B l : ℕ} {σ c : ℝ} (P : X → Vec ι) (p : Vec ι)
    {S T : Finset X} (hs : s.TreeParams (Fintype.card ι) U B l σ c)
    (ht : s.shrink*S.card < (T.card:ℝ))
    (hdeg : ∀ a ∈ T, ((neighbors (AtAngle P p s.τ) T a).card:ℝ) < 4 * (S.card:ℝ) / B) :
    pairs (corr (fun i : ↥T => unit (P i.val-p)) s.τ) ≤ s.sparse := by
  have hb : (0:ℝ) < B := by exact_mod_cast hs.slots_pos
  have hn : 0 < (T.card:ℝ) :=
    (mul_nonneg hs.level.cap.shrink.le (Nat.cast_nonneg _)).trans_lt ht
  have ht' : T.Nonempty := card_pos.mp (by exact_mod_cast hn)
  let R := corr (fun i => unit (P i-p)) s.τ
  have hm (i j : X) : R i j → AtAngle P p s.τ i j := fun h => le_of_lt h
  apply pairs_of_degrees T R ht'
  intro a ha
  have hlt : ((neighbors R T a).card:ℝ) ≤ (neighbors (AtAngle P p s.τ) T a).card :=
    by exact_mod_cast card_le_card (neighbors_mono hm T a)
  refine (hlt.trans (hdeg _ ha).le).trans ?_
  rw [div_le_iff₀ hb]
  calc
    _ ≤ (B*s.sparse*s.shrink)*(S.card:ℝ) :=
      mul_le_mul_of_nonneg_right hs.enough (by positivity)
    _ = s.sparse*(s.shrink*S.card)*B := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht.le hs.sparse) hb.le

theorem split_of_level {U B l : ℕ} {σ c R : ℝ} (P : X → Vec ι) (p : Vec ι)
    {S T : Finset X} (hs : s.TreeParams (Fintype.card ι) U B l σ c)
    (hx : OnSphere P S p R) (hR : 0 < R) (hT : T ⊆ S) (ht' : T.Nonempty)
    {f : s.Plan ι} {t : Fin l → ↥T}
    (hf : s.Level (directions U p) (fun i : ↥T => unit (P i.val-p)) f)
    (hclean : clean (corr (fun i : ↥T => unit (P i.val-p)) s.τ) t) :
    let z := fun i : ↥T => unit (P i.val-p)
    s.SizeSplit U l c P S T (univ.image (fun i => (t i).val)) (s.cached p f z) (s.capLists T z f) := by
  intro z
  have hr := s.cover_remainder p (fun i : ↥T => P i.val) hs.reps hR
    (fun i => hx _ (hT i.property)) hf hclean
  let L := s.capLists T z f
  have hl (i : Option s.Index) : L i ⊆ T := by
    cases i with
    | none => exact empty_subset _
    | some i => exact fromSubset_sub _ _
  have he (i : s.Index) (a : ↥T) : a.val ∈ L (some i) ↔ s.update f z a i :=
    fromSubset_mem _ a
  refine ⟨?_,?_,hl,?_,?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact (t i).property
  · exact card_image_le.trans (by simp)
  · intro i
    have hc : (T.card:ℝ) ≤ S.card := by exact_mod_cast card_le_card hT
    have hh := mul_le_mul_of_nonneg_left hc hs.level.cap.shrink.le
    cases i with
    | none => simpa [L,capLists] using (mul_nonneg hs.level.cap.shrink.le (Nat.cast_nonneg _)).trans hh
    | some i => exact (fromSubset_card ht' (hf.size i)).trans hh
  · intro a
    apply branches_option
    by_cases ha : a ∈ T
    · have heq : (fun i => a ∈ L (some i)) = s.update f z ⟨a,ha⟩ :=
        funext fun i => propext (he i ⟨a,ha⟩)
      rw [heq]
      exact hf.updates _
    · rw [branches_empty _ (fun i hi => ha (hl (some i) hi))]
      exact Nat.zero_le _
  · intro q hq
    apply branches_option
    have heq : (fun i => s.enter (s.cached p f z) q (some i)) =
        s.query f z (unit (q-p)) := funext fun i => propext (s.enter_cached p f z q i)
    rw [heq]
    exact hf.queries _ ⟨q,hq,rfl⟩
  · intro q hq r a ha hne
    rcases hr q hq r ⟨a,ha⟩ hne with ⟨j,hj⟩ | ⟨i,hi,hi'⟩
    · exact Or.inl ⟨(t j).val,mem_image.mpr ⟨j,mem_univ _,rfl⟩,hj⟩
    · exact Or.inr ⟨some i,(s.enter_cached p f z q i).mpr hi',(he i ⟨a,ha⟩).mpr hi⟩

theorem size_split [DecidableEq ι] {U B l : ℕ} {σ c R : ℝ}
    (P : X → Vec ι) (p : Vec ι) {S T : Finset X}
    (hs : s.TreeParams (Fintype.card ι) U B l σ c)
    (hg : ∀ i, OnGrid U (P i)) (hx : OnSphere P S p R) (hR : 0 < R)
    (hT : T ⊆ S)
    (hdeg : ∀ a ∈ T, ((neighbors (AtAngle P p s.τ) T a).card:ℝ) < 4 * (S.card:ℝ) / B) :
    ∃ tests rule L, s.SizePlan U l P p T tests rule L ∧ s.SizeSplit U l c P S T tests rule L := by
  by_cases ht : (T.card:ℝ) ≤ s.shrink*S.card
  · exact ⟨_,_,_,s.direct_split P p ht⟩
  have hn : 0 < (T.card:ℝ) :=
    (mul_nonneg hs.level.cap.shrink.le (Nat.cast_nonneg _)).trans_lt (lt_of_not_ge ht)
  have ht' : T.Nonempty := card_pos.mp (by exact_mod_cast hn)
  haveI : Nonempty ↥T := ht'.to_subtype
  let x (i : ↥T) := P i.val
  let z (i : ↥T) := unit (P i.val-p)
  have hp := s.sparse_of_large P p hs (lt_of_not_ge ht) hdeg
  obtain ⟨f,t,hb,hf,hclean,_⟩ := s.sphere_level p x hs.level hs.reps
    (fun i => hg i.val) hR (fun i => hx _ (hT i.property)) hp
  exact ⟨_,_,_,.caps f t hb hclean,s.split_of_level P p hs hx hR hT ht' hf hclean⟩

end Scale
end DetANN
