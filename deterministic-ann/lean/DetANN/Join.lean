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

variable {s : Scale} {B U : ℕ} {ι X : Type*} [Fintype ι] [DecidableEq ι]
    {P : X → Vec ι} {S T tests : Finset X} {c : ℝ} {l F C : ℕ}

theorem handles_node
    {rule : s.Rule ι}
    {R : RadiusSlot B (Fintype.card ι) U → Finset X}
    {L : Option s.Index → Finset X}
    {rad : RadiusSlot B (Fintype.card ι) U → s.Tree B U ι X}
    {sub : Option s.Index → s.Tree B U ι X}
    {p : Vec ι} {r : ℝ} (hx : OnSphere P S p r) (hp : 0 < r)
    (pivots : RadialPlan P p s.τ S T R)
    (plan : s.SizePlan U l P p T tests rule L)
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
  have combine (v : ℕ) (nR : RadiusSlot B (Fintype.card ι) U → ℕ)
      (nL : Option s.Index → ℕ) (hv : v ≤ S.card*(l+1))
      (cr : ∀ i, nR i ≤ (R i).card * allowance l A s.dataBranch (F+1) C)
      (cl : ∀ i, nL i ≤ (L i).card * allowance l A s.dataBranch F (C+1)) :
      v + (∑ i, nR i) + ∑ i, nL i ≤ S.card * allowance l A s.dataBranch (F+1) (C+1) := by
    have hc (x : X) : branches (fun i => x ∈ R i) ≤ A :=
      (branches_le_card _).trans_eq ha
    have hrad := cost_children S R nR hR hc cr
    have hsub := cost_children S L nL (fun i => (hs.sub i).trans hT) hs.data cl
    exact (Nat.add_le_add (Nat.add_le_add le_rfl hrad) hsub).trans
      (allowance_population l A s.dataBranch F C S.card hv)
  constructor
  · choose nR ar cr using fun i => (hr i).construction
    choose nL al cl using fun i => (hl i).construction
    exact ⟨_,.node hne hx hp pivots plan ar al,combine _ _ _
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos l)) cr cl⟩
  · rw [records]
    exact combine _ _ _ (ht.trans (Nat.le_mul_of_pos_left _ (card_pos.mpr hne)))
      (fun i => (hr i).storage) (fun i => (hl i).storage)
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
