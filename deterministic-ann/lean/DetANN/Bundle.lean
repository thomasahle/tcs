import DetANN.Exact

/-!
For subpolynomial dimension store one structure per positive radius.
The closest of their answers is an approximate nearest neighbour.
The radius-one structure also handles exact matches.
-/
open DetANN.Sizes DetANN.Rational DetANN.Large
namespace DetANN.Bundle

variable {n D a g k : ℕ}

abbrev Slot (D : ℕ) := Fin (max D 1)
abbrev Index (n D : ℕ) := Blocks.Table (max D 1) (Store n D)

def assemble (a g k : ℕ) (P : Words n D) : Index n D :=
  Blocks.cache fun i => Large.assemble a g k (i.val+1) P

def index (c u : ℚ) (P : Words n D) :=
  assemble (first c (scale n)) (second c u (scale n)) ⌈c+2⌉₊ P

def candidates (S : Index n D) (P : Words n D) (y : Fin D → Bool) : List (Fin n) :=
  (List.finRange (max D 1)).filterMap (fun i => (S i).answer P y)

def answer (S : Index n D) (P : Words n D) (y : Fin D → Bool) : Option (Fin n) :=
  (candidates S P y).argmin (fun j => hamming (P j) y)

def cells (S : Index n D) : ℕ := ∑ i, (1+(S i).cells)

def ticks (S : Index n D) (y : Fin D → Bool) :=
  ∑ i, (2*(D+1)+(S i).ticks y)

noncomputable section
open Real

variable {c γ : ℝ} {S : Index n D} {P : Words n D}

def Correct (S : Index n D) (P : Words n D) (c : ℝ) :=
  ∀ y, ∃ i, answer S P y = some i ∧
    ∀ j, (hamming (P i) y:ℝ) ≤ c*hamming (P j) y

def Enough (S : Index n D) (P : Words n D) (c : ℝ) :=
  ∀ y j, ∃ i ∈ candidates S P y, (hamming (P i) y:ℝ) ≤ c*hamming (P j) y

theorem correct_of_enough (hn : 0 < n) (he : Enough S P c) : Correct S P c := by
  intro y
  unfold answer
  cases h : (candidates S P y).argmin (fun j => hamming (P j) y) with
  | none =>
    obtain ⟨i,hi,_⟩ := he y ⟨0,hn⟩
    rw [List.argmin_eq_none.mp h] at hi
    exact (List.not_mem_nil hi).elim
  | some i =>
    refine ⟨i,rfl,fun j => ?_⟩
    obtain ⟨z,hz,hh⟩ := he y j
    have hu := List.le_of_mem_argmin hz
      (show i ∈ (candidates S P y).argmin (fun j => hamming (P j) y) from h)
    exact (Nat.cast_le.mpr hu).trans hh

theorem enough (hc : 1 < c) (hk : c+2 ≤ k) (γ : ℝ) (P : Words n D) :
    Enough (assemble (mesh (1-1/c) (scale n)) (mesh γ (scale n)) k P) P c := by
  intro y j
  let d := hamming (P j) y
  have hd : d ≤ D := by
    unfold d
    rw [Parity.dist_card]
    simpa using Finset.card_le_univ (Finset.univ.filter (fun i => P j i ≠ y i))
  let s : Slot D := ⟨d-1,by omega⟩
  have h : Large.Correct P c d (Large.assemble (mesh (1-1/c) (scale n))
      (mesh γ (scale n)) k (s.val+1) P) := by
    by_cases hz : d = 0
    · have he : s.val+1 = 1 := by simp [s,hz]
      rw [he,hz]
      exact Large.assemble_exact hc hk γ _
    · rw [show s.val+1 = d from Nat.sub_add_cancel (by omega)]
      exact Large.assemble_correct hc hk γ _ _
  obtain ⟨x,hx,he⟩ := h y ⟨j,le_rfl⟩
  refine ⟨x,?_,he⟩
  rw [candidates,assemble,Blocks.cache_eq]
  exact List.mem_filterMap.mpr ⟨s,List.mem_finRange s,hx⟩

theorem assemble_correct (hc : 1 < c) (hk : c+2 ≤ k) (γ : ℝ) (P : Words n D) (hn : 0 < n) :
    Correct (assemble (mesh (1-1/c) (scale n)) (mesh γ (scale n)) k P) P c :=
  correct_of_enough hn (enough hc hk γ P)

theorem index_correct {c u : ℚ} (P : Words n D) (hn : 0 < n) (hc : 1 < (c:ℝ)) (hu : 0 ≤ (u:ℝ)) :
    Correct (index c u P) P c := by
  rw [index,first_eq,second_eq hc hu,coefficient_cast]
  exact assemble_correct hc (Nat.le_ceil _) _ _ hn

theorem index_promised {c u : ℚ} (P : Words n D) (hc : 1 < (c:ℝ)) (hu : 0 ≤ (u:ℝ))
    (y : Fin D → Bool) (r : ℝ) (hne : ∃ i, (hamming (P i) y:ℝ) ≤ r) :
    ∃ j, answer (index c u P) P y = some j ∧ (hamming (P j) y:ℝ) ≤ (c:ℝ)*r := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨j,hj,h⟩ := index_correct P ((Nat.zero_le _).trans_lt i.isLt) hc hu y
  exact ⟨j,hj,(h i).trans (mul_le_mul_of_nonneg_left hi (by linarith))⟩

end
end DetANN.Bundle
