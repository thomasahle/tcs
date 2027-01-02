import DetANN.Spheres

/-!
A deterministic pivot finder using exact counts and the least eligible
index. This variant uses polynomial preprocessing. Its terminal list
satisfies a stronger degree bound than required for the fast test.
-/
open Finset
namespace DetANN

variable {X : Type*} [LinearOrder X]

def hood (q : X → X → Bool) (S : Finset X) (x : X) := S.filter fun a => q x a = true

def eligible (q : X → X → Bool) (m B : ℕ) (S : Finset X) :=
  S.filter fun a => m ≤ (hood q S a).card * B

def findPivots (q : X → X → Bool) (m B : ℕ) : ℕ → Finset X → Finset X × Finset X
  | 0, S => (S,∅)
  | fuel+1, S =>
    let U := eligible q m B S
    if h : U.Nonempty then
      let a := U.min' h
      let pair := findPivots q m B fuel (S \ hood q S a)
      (pair.1, insert a pair.2)
    else (S,∅)

def place (G : Finset X) {B : ℕ} (i : Fin B) : Option X := (G.sort (· ≤ ·))[i.val]?

theorem place_in {G : Finset X} {B : ℕ} {a : X} {i : Fin B}
    (hi : place G i = some a) : a ∈ G :=
  (mem_sort _).mp (List.mem_iff_getElem?.mpr ⟨i.val,hi⟩)

theorem place_all {G : Finset X} {B : ℕ} {a : X} (h : G.card ≤ B) (ha : a ∈ G) :
    ∃ i : Fin B, place G i = some a := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ((mem_sort (· ≤ ·)).mpr ha)
  have he := (List.getElem?_eq_some_iff.mp hi).choose
  rw [length_sort] at he
  exact ⟨⟨i,he.trans_le h⟩,hi⟩

omit [LinearOrder X] in
theorem hood_eq {q : X → X → Bool} {Q : X → X → Prop}
    (hq : ∀ a b, q a b = true ↔ Q a b) (S : Finset X) (a : X) :
    hood q S a = neighbors Q S a := by
  ext i
  simp [hood,neighbors,hq]

omit [LinearOrder X] in
theorem peel_step {R Q : X → X → Prop} {S T G H W : Finset X} {a : X}
    {small large : ℝ} (ha : a ∈ S) (hc : small ≤ ((neighbors Q S a).card:ℝ))
    (htrace : PeelTrace R Q small large H T G)
    (hh : ∀ i, i ∈ H ↔ i ∈ S ∧ i ∉ neighbors Q S a)
    (hw : ∀ i, i ∈ W ↔ i = a ∨ i ∈ G) :
    PeelTrace R Q small large S T W := by
  classical
  have he : H = S \ neighbors Q S a := by ext i; rw [hh,mem_sdiff]
  have hw' : W = insert a G := by ext i; rw [hw,mem_insert]
  rw [he] at htrace
  rw [hw']
  exact .remove ha hc htrace

theorem findPivots_trace {q : X → X → Bool} {R Q : X → X → Prop}
    (hq : ∀ a b, q a b = true ↔ Q a b) (hr : ∀ a b, R a b → Q a b)
    {m B : ℕ} (hm : 0 < m) (hb : 0 < B) (fuel : ℕ) (S : Finset X) (hs : S.card ≤ fuel) :
    PeelTrace R Q (m/B) (4*m/B) S (findPivots q m B fuel S).1 (findPivots q m B fuel S).2 := by
  have hb' : (0:ℝ) < B := by exact_mod_cast hb
  induction fuel generalizing S with
  | zero =>
    rw [findPivots]
    apply PeelTrace.stop
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    simp [he]
  | succ fuel ih =>
    rw [findPivots]
    split
    next h =>
      let a := (eligible q m B S).min' h
      obtain ⟨ha,hc⟩ := mem_filter.mp (min'_mem _ h)
      have hd : (m:ℝ)/B ≤ ((neighbors Q S a).card:ℝ) := by
        rw [div_le_iff₀ hb',← hood_eq hq]
        exact_mod_cast hc
      have hh : (S \ hood q S a).card ≤ fuel := by
        have h₁ := card_sdiff_add_card_eq_card
          (show hood q S a ⊆ S from filter_subset _ _)
        have h₂ : 0 < (hood q S a).card := by
          apply Nat.pos_of_ne_zero
          intro h0
          change m ≤ (hood q S a).card * B at hc
          rw [h0,zero_mul] at hc
          omega
        omega
      have he := ih _ hh
      exact peel_step ha hd he (fun i => by rw [mem_sdiff,hood_eq hq])
        (fun i => mem_insert)
    next h =>
      apply PeelTrace.stop
      intro a ha
      have hl : (hood q S a).card * B < m :=
        lt_of_not_ge (fun he => h ⟨a,mem_filter.mpr ⟨ha,he⟩⟩)
      rw [hood_eq hq] at hl
      have hl' : ((neighbors Q S a).card:ℝ) * B < m := by exact_mod_cast hl
      have ha' : ((neighbors R S a).card:ℝ) ≤ (neighbors Q S a).card :=
        by exact_mod_cast card_le_card (neighbors_mono hr S a)
      apply ha'.trans_lt
      rw [lt_div_iff₀ hb']
      linarith [Nat.cast_nonneg (α := ℝ) m]

end DetANN
