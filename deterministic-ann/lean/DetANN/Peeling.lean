import DetANN.Representatives

/-!
Repeatedly remove a large neighbourhood. Only the list of centres and the
residual indices are needed to certify the routing. A centre can cover all
points of its cap, including points already covered by an earlier centre.
-/
noncomputable section
open Real Finset
open scoped Classical
namespace DetANN

variable {X : Type*}

def neighbors (R : X → X → Prop) (s : Finset X) (x : X) := s.filter (R x)

theorem neighbors_mono {R Q : X → X → Prop} (hq : ∀ a b, R a b → Q a b)
    (s : Finset X) (x : X) : neighbors R s x ⊆ neighbors Q s x :=
  fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1, hq _ _ (mem_filter.mp hi).2⟩

/-- An ordered history of removals. Each step records an actual pivot
and removes exactly its current neighbourhood. The two thresholds remain
fixed throughout the history. -/
inductive PeelTrace (R Q : X → X → Prop) (small large : ℝ) :
    Finset X → Finset X → Finset X → Prop
  | stop (S : Finset X) (sparse : ∀ a ∈ S, ((neighbors R S a).card:ℝ) < large) :
      PeelTrace R Q small large S S ∅
  | remove {S T G : Finset X} {a : X} (ha : a ∈ S)
      (count : small ≤ ((neighbors Q S a).card:ℝ))
      (rest : PeelTrace R Q small large (S \ neighbors Q S a) T G) :
      PeelTrace R Q small large S T (insert a G)

/-- The tolerances are relative to the original node, even in recursive calls.
A pivot need only pass the weaker relation at the smaller count threshold. -/
theorem peel_aux {R Q : X → X → Prop} (hq : ∀ a b, R a b → Q a b)
    {small large : ℝ} (hsmall : 0 < small) (hle : small ≤ large)
    (S : Finset X) :
    ∃ T G : Finset X, PeelTrace R Q small large S T G := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∀ a ∈ S, ((neighbors R S a).card:ℝ) < large
    · exact ⟨S,∅,.stop _ h⟩
    have pivot : ∃ a ∈ S, small ≤ ((neighbors Q S a).card:ℝ) := by
      push Not at h
      obtain ⟨a,ha,hh⟩ := h
      exact ⟨a,ha,(hle.trans hh).trans (by exact_mod_cast card_le_card (neighbors_mono hq S a))⟩
    obtain ⟨a,ha,hh⟩ := pivot
    let B := neighbors Q S a
    have hB : B ⊆ S := filter_subset _ _
    have hb : 0 < B.card := by exact_mod_cast hsmall.trans_le hh
    have hsum : (S \ B).card + B.card = S.card := card_sdiff_add_card_eq_card hB
    have hless : S \ B ⊂ S :=
      ⟨sdiff_subset, fun h => by have := card_le_card h; omega⟩
    obtain ⟨T,G,trace⟩ := ih _ hless
    exact ⟨T,insert a G,.remove ha hh trace⟩

theorem PeelTrace.summary {R Q : X → X → Prop} {small large : ℝ} (hsmall : 0 < small)
    {S T G : Finset X} (ht : PeelTrace R Q small large S T G) :
    T ⊆ S ∧ G ⊆ S ∧
      (∀ a ∈ S, a ∈ T ∨ ∃ i ∈ G, Q i a) ∧
      (G.card:ℝ) * small + T.card ≤ S.card ∧
      ∀ a ∈ T, ((neighbors R T a).card:ℝ) < large := by
  induction ht with
  | stop S h => exact ⟨Subset.rfl, empty_subset _, fun a ha => Or.inl ha, by simp, h⟩
  | @remove S T G a ha hh trace ih =>
    obtain ⟨hT,hG,cover,cap,sparse⟩ := ih
    let B := neighbors Q S a
    have hB : B ⊆ S := filter_subset _ _
    have hsum : (S \ B).card + B.card = S.card := card_sdiff_add_card_eq_card hB
    have hs : S \ B ⊆ S := sdiff_subset
    refine ⟨hT.trans hs, insert_subset ha (hG.trans hs), ?_, ?_, sparse⟩
    · intro i hi
      by_cases hbi : i ∈ B
      · exact Or.inr ⟨a, mem_insert_self _ _, (mem_filter.mp hbi).2⟩
      rcases cover i (mem_sdiff.mpr ⟨hi,hbi⟩) with ht | ⟨j,hj,hij⟩
      · exact Or.inl ht
      · exact Or.inr ⟨j,mem_insert_of_mem hj,hij⟩
    · have hcard : ((insert a G).card:ℝ) ≤ G.card + 1 := by exact_mod_cast card_insert_le a G
      have he : ((S \ B).card:ℝ) + B.card = S.card := by exact_mod_cast hsum
      change small ≤ (B.card:ℝ) at hh
      linarith [mul_le_mul_of_nonneg_right hcard hsmall.le]

theorem PeelTrace.bound {R Q : X → X → Prop} {B : ℕ} (hB : 0 < B)
    {S T G : Finset X} (hS : S.Nonempty)
    (trace : PeelTrace R Q (S.card/B) (4*S.card/B) S T G) :
    T ⊆ S ∧ G ⊆ S ∧ G.card ≤ B ∧
      (∀ a ∈ S, a ∈ T ∨ ∃ i ∈ G, Q i a) ∧
      ∀ a ∈ T, ((neighbors R T a).card:ℝ) < 4 * (S.card:ℝ) / B := by
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  have hs : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
  have hd : 0 < (S.card:ℝ)/B := div_pos hs hb
  obtain ⟨hT,hG,hc,hn,hr⟩ := trace.summary hd
  refine ⟨hT,hG,?_,hc,hr⟩
  suffices (G.card:ℝ) ≤ B by exact_mod_cast this
  apply le_of_mul_le_mul_right _ hd
  rw [mul_div_cancel₀ _ hb.ne']
  linarith [Nat.cast_nonneg (α := ℝ) T.card]

/-- At most B centres, each covering one cap. Any residual point has fewer
than 4/B times the original population in its stricter neighbourhood. -/
theorem peel {R Q : X → X → Prop} (hq : ∀ a b, R a b → Q a b)
    {B : ℕ} (hB : 0 < B) (S : Finset X) (hS : S.Nonempty) :
    ∃ T G : Finset X, PeelTrace R Q (S.card/B) (4*S.card/B) S T G ∧
      T ⊆ S ∧ G ⊆ S ∧ G.card ≤ B ∧
      (∀ a ∈ S, a ∈ T ∨ ∃ i ∈ G, Q i a) ∧
      ∀ a ∈ T, ((neighbors R T a).card:ℝ) < 4 * (S.card:ℝ) / B := by
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  have hs : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
  have hd : 0 < (S.card:ℝ)/B := div_pos hs hb
  obtain ⟨T,G,trace⟩ := peel_aux hq hd
    (show (S.card:ℝ)/B ≤ 4 * S.card / B from
      div_le_div_of_nonneg_right (by linarith) hb.le) S
  exact ⟨T,G,trace,trace.bound hB hS⟩

/-- Totalize a short finite list into B optional slots without requiring
a default element of the ambient type. -/
theorem slots {B : ℕ} (G : Finset X) (h : G.card ≤ B) :
    ∃ f : Fin B → Option X, (∀ a ∈ G, ∃ i, f i = some a) ∧
      ∀ i a, f i = some a → a ∈ G := by
  let e : ↥G ↪ Fin B := (Fintype.equivFin ↥G).toEmbedding.trans
    (Fin.castLEEmb (by simpa using h))
  let f (i : Fin B) : Option X := if h : ∃ a : ↥G, e a = i then some h.choose.val else none
  refine ⟨f,?_,?_⟩
  · intro a ha
    let x : ↥G := ⟨a,ha⟩
    have he : ∃ y, e y = e x := ⟨x,rfl⟩
    refine ⟨e x, ?_⟩
    rw [show f (e x) = some he.choose.val from dif_pos he, e.injective he.choose_spec]
  · intro i a hi
    unfold f at hi
    split at hi
    · cases hi
      exact Subtype.property _
    · contradiction

/-- Neighbour counts in the original ambient list control the pair
density inside the residual, whose elements are now a subtype. -/
theorem pairs_of_degrees (T : Finset X) (R : X → X → Prop)
    (hT : T.Nonempty) {ε : ℝ}
    (h : ∀ i ∈ T, ((neighbors R T i).card:ℝ) ≤ ε * T.card) :
    pairs (fun x y : ↥T => R x.val y.val) ≤ ε := by
  haveI : Nonempty ↥T := hT.to_subtype
  have ht : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr hT
  rw [pairs_mean]
  apply le_trans _ (mean_const (Ω := ↥T) ε).le
  apply mean_mono
  intro i
  change mass (fun j : ↥T => R i.val j.val) ≤ ε
  rw [mass_eq_count, Fintype.card_coe, div_le_iff₀ ht]
  apply le_trans _ (h _ i.property)
  exact_mod_cast card_le_card_of_injOn Subtype.val
    (fun j hj => mem_filter.mpr ⟨j.property, (mem_filter.mp hj).2⟩)
    (fun _ _ _ _ he => Subtype.ext he)

end DetANN
