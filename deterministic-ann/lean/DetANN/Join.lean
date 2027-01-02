import DetANN.Tree

/-!
Glue the two sorts of verified subtrees into a verified node.
At size steps the total number of data copies is controlled by data
degrees. At query time the relevant degree is the query degree.
-/
noncomputable section
open Real Finset
open scoped Classical
namespace DetANN.Scale.Tree

variable {s : Scale} {B U : ℕ} {ι X : Type*} [Fintype ι]
    {P : X → Vec ι} {S T tests : Finset X} {c : ℝ} {l F C : ℕ}

theorem handles_node
    {rule : s.Rule ι}
    {R : RadiusSlot B (Fintype.card ι) U → Finset X}
    {L : Option s.Index → Finset X}
    {rad : RadiusSlot B (Fintype.card ι) U → s.Tree B U ι X}
    {sub : Option s.Index → s.Tree B U ι X}
    (hne : S.Nonempty) (hT : T ⊆ S)
    (hcov : ∀ a ∈ S, a ∈ T ∨ ∃ i, a ∈ R i)
    (hR : ∀ i, R i ⊆ S)
    (hs : s.SizeSplit U l c P S T tests rule L)
    (hr : ∀ i, (rad i).Handles P (R i) c l (F+1) C)
    (hl : ∀ i, (sub i).Handles P (L i) c l F (C+1)) :
    (node tests rule rad sub).Handles P S c l (F+1) (C+1) := by
  let A := radiusBranch B (Fintype.card ι) U
  have ha : Fintype.card (RadiusSlot B (Fintype.card ι) U) = A := radius_card _ _ _
  have ht := Nat.add_le_add_right hs.check_count 1
  constructor
  · rw [records]
    have hc (x : X) : branches (fun i => x ∈ R i) ≤ A :=
      (branches_le_card _).trans_eq ha
    have hrad := cost_children S R (fun i => (rad i).records) hR hc
      (fun i => (hr i).storage)
    have hsub := cost_children S L (fun i => (sub i).records)
      (fun i => (hs.sub i).trans hT) hs.data (fun i => (hl i).storage)
    exact (Nat.add_le_add (Nat.add_le_add ht hrad) hsub).trans
      (allowance_population l A s.dataBranch F C S.card (card_pos.mpr hne))
  · intro q hq
    rw [work]
    have hrad : ∑ i, (rad i).work q ≤ A * allowance l A s.queryBranch (F+1) C := by
      apply (sum_le_sum (fun i _ => (hr i).visits _ hq)).trans
      rw [sum_const, smul_eq_mul, card_univ, ha]
    have hsub := visit_children (s.enter rule q) (fun i => (sub i).work q)
      (hs.query q hq) (fun i => (hl i).visits _ hq)
    exact (Nat.add_le_add (Nat.add_le_add ht hrad) hsub).trans
      (allowance_step l A s.queryBranch F C)
  · intro q a h
    rcases mem_probe.mp h with ha | ⟨i,hi⟩ | ⟨i,_,hi⟩
    · exact hT (hs.check_sub ha)
    · exact hR i ((hr i).sub q hi)
    · exact hT (hs.sub i ((hl i).sub q hi))
  · intro q hq r a ha hne
    rcases hcov _ ha with h | ⟨i,hi⟩
    · rcases hs.cover _ hq r a h hne with ⟨j,hj,hnear⟩ | ⟨i,hi,h'⟩
      · exact ⟨j,mem_probe.mpr (Or.inl hj),hnear⟩
      · obtain ⟨j,hj,hnear⟩ := (hl i).near _ hq r a h' hne
        exact ⟨j,mem_probe.mpr (Or.inr (Or.inr ⟨i,hi,hj⟩)),hnear⟩
    · obtain ⟨j,hj,hnear⟩ := (hr i).near _ hq r a hi hne
      exact ⟨j,mem_probe.mpr (Or.inr (Or.inl ⟨i,hj⟩)),hnear⟩

end DetANN.Scale.Tree
