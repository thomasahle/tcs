import DetANN.Accounting

/-!
The stored tree contains query rules, test indices and child pointers.
The sets of data used to prove correctness are *not* consulted in a
query. A vacant slot has no node. Every nonempty node counts one unit
plus its individual test indices in the two resource measures.
-/
noncomputable section
open Real Finset
open scoped Classical
namespace DetANN.Scale

inductive Tree (s : Scale) (B U : ℕ) (ι X : Type*) [Fintype ι] where
  | empty
  | leaf (a : X)
  | node (tests : Finset X) (rule : s.Rule ι)
      (rad : RadiusSlot B (Fintype.card ι) U → Tree s B U ι X)
      (sub : Option s.Index → Tree s B U ι X)

variable {s : Scale} {B U : ℕ} {ι X : Type*} [Fintype ι]

abbrev radiusBranch (B D U : ℕ) := B * distCount D U

theorem radius_card (B D U : ℕ) :
    Fintype.card (RadiusSlot B D U) = radiusBranch B D U := by
  simp [RadiusSlot, radiusBranch]

namespace Tree

def probe (q : Vec ι) : s.Tree B U ι X → Finset X
  | .empty => ∅
  | .leaf a => {a}
  | .node tests rule rad sub =>
    tests ∪ (univ.biUnion fun i => probe q (rad i)) ∪
      ((univ.filter (s.enter rule q)).biUnion fun i => probe q (sub i))

def records : s.Tree B U ι X → ℕ
  | .empty => 0
  | .leaf _ => 1
  | .node tests _ rad sub =>
    tests.card + 1 + (∑ i, records (rad i)) + ∑ i, records (sub i)

def work (q : Vec ι) : s.Tree B U ι X → ℕ
  | .empty => 0
  | .leaf _ => 1
  | .node tests rule rad sub =>
    tests.card + 1 + (∑ i, work q (rad i)) +
      ∑ i ∈ univ.filter (s.enter rule q), work q (sub i)

theorem mem_probe {tests : Finset X} {rule : s.Rule ι}
    {rad : RadiusSlot B (Fintype.card ι) U → s.Tree B U ι X}
    {sub : Option s.Index → s.Tree B U ι X} {q : Vec ι} {a : X} :
    a ∈ (node tests rule rad sub).probe q ↔ a ∈ tests ∨
      (∃ i, a ∈ (rad i).probe q) ∨ ∃ i, s.enter rule q i ∧ a ∈ (sub i).probe q := by
  simp only [probe, mem_union, mem_biUnion, mem_filter, mem_univ, true_and, or_assoc]

theorem probe_count (t : s.Tree B U ι X) (q : Vec ι) :
    (t.probe q).card ≤ t.work q := by
  induction t with
  | empty => simp [probe, work]
  | leaf => simp [probe, work]
  | node tests rule rad sub ihr ihs =>
    rw [probe, work]
    apply (card_union_le _ _).trans
    apply add_le_add
    · apply (card_union_le _ _).trans
      exact add_le_add (by omega)
        ((card_biUnion_le).trans (sum_le_sum (fun i _ => ihr i)))
    · exact (card_biUnion_le).trans (sum_le_sum (fun i _ => ihs i))

variable [DecidableEq ι]

/-- Every input list is accounted for, with multiplicity across nodes.
The integer index is the sum of all node populations, including leaves.
The proof carries the actual removal and conditional-minimization traces.
None of these proof objects is stored in the tree. -/
inductive Assembled (P : X → Vec ι) (l : ℕ) :
    Finset X → s.Tree B U ι X → ℕ → Prop
  | empty : Assembled P l ∅ .empty 0
  | leaf {S : Finset X} {a : X} (ha : a ∈ S) (he : ∀ b ∈ S, P b = P a) :
      Assembled P l S (.leaf a) S.card
  | node {S T tests : Finset X} {rule : s.Rule ι}
      {R : RadiusSlot B (Fintype.card ι) U → Finset X}
      {L : Option s.Index → Finset X}
      {rad : RadiusSlot B (Fintype.card ι) U → s.Tree B U ι X}
      {sub : Option s.Index → s.Tree B U ι X}
      {nR : RadiusSlot B (Fintype.card ι) U → ℕ} {nL : Option s.Index → ℕ}
      {p : Vec ι} {r : ℝ} (input : S.Nonempty)
      (sphere : OnSphere P S p r) (pos : 0 < r)
      (pivots : RadialPlan P p s.τ S T R)
      (sizes : s.SizePlan U l P p T tests rule L)
      (radial : ∀ i, Assembled P l (R i) (rad i) (nR i))
      (sized : ∀ i, Assembled P l (L i) (sub i) (nL i)) :
      Assembled P l S (.node tests rule rad sub) (S.card + (∑ i, nR i) + ∑ i, nL i)

/-- The domain of the query is the entire grid. The same tree serves
every squared radius, even if some data vectors coincide. -/
structure Handles (P : X → Vec ι) (S : Finset X) (c : ℝ) (l F C : ℕ)
    (t : s.Tree B U ι X) : Prop where
  construction : ∃ w, Assembled P l S t w ∧
    w ≤ S.card * allowance l (radiusBranch B (Fintype.card ι) U) s.dataBranch F C
  storage : t.records ≤ S.card * allowance l (radiusBranch B (Fintype.card ι) U) s.dataBranch F C
  visits (q : Vec ι) : OnGrid U q →
    t.work q ≤ allowance l (radiusBranch B (Fintype.card ι) U) s.queryBranch F C
  sub (q : Vec ι) : t.probe q ⊆ S
  near (q : Vec ι) : OnGrid U q → ∀ r : ℝ, ∀ a ∈ S, sqn (P a-q) ≤ r →
    ∃ j ∈ t.probe q, sqn (P j-q) ≤ c*r

theorem handles_empty (P : X → Vec ι) (c : ℝ) (l F C : ℕ) :
    (empty : s.Tree B U ι X).Handles P ∅ c l F C := by
  refine ⟨⟨0,.empty, Nat.zero_le _⟩,?_,?_,?_,?_⟩ <;> simp [probe, records, work]

theorem handles_leaf (P : X → Vec ι) {S : Finset X} {a : X} {c : ℝ}
    (l F C : ℕ) (hc : 1 ≤ c) (ha : a ∈ S) (he : ∀ b ∈ S, P b = P a) :
    (leaf a : s.Tree B U ι X).Handles P S c l F C := by
  constructor
  · exact ⟨S.card,.leaf ha he,Nat.le_mul_of_pos_right _ (allowance_pos _ _ _ _ _)⟩
  · rw [records]
    have hn := card_pos.mpr (show S.Nonempty from ⟨a,ha⟩)
    exact Nat.mul_pos hn (allowance_pos _ _ _ _ _)
  · intro q _
    rw [work]
    exact allowance_pos _ _ _ _ _
  · intro q
    simpa [probe] using ha
  · intro q _ r b hb hr
    rw [he _ hb] at hr
    exact ⟨a,by simp [probe],hr.trans (le_mul_of_one_le_left ((sqn_nonneg _).trans hr) hc)⟩

end Tree
end DetANN.Scale
