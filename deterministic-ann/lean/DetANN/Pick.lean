import DetANN.PivotSearch
import DetANN.Routing

/-!
Greedy representative choice from a sparse residual. The exact
neighbour count at each point ensures that the list of available
indices cannot be exhausted.
-/
open Finset
namespace DetANN

variable {X : Type*} [LinearOrder X]

def pick (q : X → X → Bool) (start : X) : (l : ℕ) → Finset X → Fin l → X
  | 0, _ => Fin.elim0
  | l+1, S =>
    let a := if h : S.Nonempty then S.min' h else start
    Fin.cons a (pick q start l (S \ hood q S a))

theorem pick_spec {q : X → X → Bool} (start : X) (T : Finset X)
    {d : ℝ} (hd : 0 ≤ d) (hc : ∀ a ∈ T, ((hood q T a).card:ℝ) ≤ d)
    (l : ℕ) (S : Finset X) (hs : S ⊆ T) (hh : (l:ℝ)*d < S.card) :
    (∀ i, pick q start l S i ∈ S) ∧
    ∀ i j, i < j → q (pick q start l S i) (pick q start l S j) = false := by
  induction l generalizing S with
  | zero => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ l ih =>
    have hn : S.Nonempty := card_pos.mp (by
      exact_mod_cast lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _) hd) hh)
    let a := S.min' hn
    have ha : a ∈ S := min'_mem S hn
    let V := S \ hood q S a
    have hv : V ⊆ S := sdiff_subset
    have hl : (l:ℝ)*d < V.card := by
      have he : (V.card:ℝ) + (hood q S a).card = S.card := by
        exact_mod_cast card_sdiff_add_card_eq_card
          (show hood q S a ⊆ S from filter_subset _ _)
      have hh' : ((hood q S a).card:ℝ) ≤ (hood q T a).card :=
        by exact_mod_cast card_le_card (filter_subset_filter _ hs)
      rw [Nat.cast_succ] at hh
      linarith [hc a (hs ha)]
    obtain ⟨hmem,hsep⟩ := ih V (hv.trans hs) hl
    have hp : pick q start (l+1) S = Fin.cons a (pick q start l V) := by
      rw [pick,dif_pos hn]
    rw [hp]
    constructor
    · intro i
      cases i using Fin.cases with
      | zero => simpa using ha
      | succ i => simpa using hv (hmem i)
    · intro i j hij
      cases j using Fin.cases with
      | zero => exact (Nat.not_lt_zero _ hij).elim
      | succ j =>
        cases i using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          obtain ⟨hm,hno⟩ := mem_sdiff.mp (hmem j)
          exact Bool.eq_false_iff.mpr (fun hb => hno (mem_filter.mpr ⟨hm,hb⟩))
        | succ i => simpa using hsep i j (Fin.succ_lt_succ_iff.mp hij)

namespace Scale

variable {s : Scale} {D B l : ℕ} {σ c : ℝ}

omit [LinearOrder X] in
theorem residual_room (hs : s.TreeParams D 1 B l σ c) {S T : Finset X}
    (ht : s.shrink*S.card < (T.card:ℝ)) :
    (l:ℝ)*(4*S.card/B) < T.card := by
  have hb : (0:ℝ) < B := by exact_mod_cast hs.slots_pos
  have hl : 1 ≤ (l:ℝ) := by exact_mod_cast hs.reps.count
  have he : (l:ℝ)*s.sparse ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by nlinarith : (l:ℝ) ≤ l^2) hs.sparse).trans hs.reps.sparse.le
  apply lt_of_le_of_lt _ ht
  rw [← mul_div_assoc,div_le_iff₀ hb]
  calc
    _ ≤ (l:ℝ)*(B*s.sparse*s.shrink*S.card) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs.enough (by positivity)) (by positivity)
    _ = (l*s.sparse)*(s.shrink*S.card*B) := by ring
    _ ≤ _ := mul_le_of_le_one_left
      (mul_nonneg (mul_nonneg hs.level.cap.shrink.le (by positivity)) hb.le) he

end Scale
end DetANN
