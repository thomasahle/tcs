import DetANN.DrawScores
import DetANN.SignOrder

/-!
Executable coordinate minimization with rational objectives. Start with
a constant assignment, visit the given list from the end, and fix each
fresh coordinate at a minimizer. An enumeration covers all possible
choices and its order determines the tie rule.
-/
open Finset
namespace DetANN

variable {I Ω V : Type*}

def chooseValue (a : Ω) (l : List Ω) (f : Ω → ℚ) : Ω :=
  (l.argmin f).getD a

theorem chooseValue_le (a : Ω) (l : List Ω) (hl : ∀ b, b ∈ l)
    (f : Ω → ℚ) (b : Ω) : f (chooseValue a l f) ≤ f b := by
  unfold chooseValue
  cases h : l.argmin f with
  | none => exact (List.not_mem_nil ((List.argmin_eq_none.mp h) ▸ hl b)).elim
  | some c => exact List.le_of_mem_argmin (hl b) (show c ∈ l.argmin f from h)

variable [DecidableEq I]

def assigned (a : Ω) (l : List (I × Ω)) : I → Ω :=
  l.foldr (fun p y => Function.update y p.1 p.2) (fun _ => a)

/-- Materialize one assignment per new coordinate. Later scores read
the chosen entries without invoking any earlier minimizations. -/
def decisions (a : Ω) (values : List Ω) (score : Finset I → (I → Ω) → ℚ) :
    List I → List (I × Ω)
  | [] => []
  | i :: l =>
    let tail := decisions a values score l
    if i ∈ l then tail else
    let x := assigned a tail
    (i,chooseValue a values (fun b =>
      score (insert i l.toFinset) (Function.update x i b))) :: tail

def chooseAll (a : Ω) (values : List Ω) (score : Finset I → (I → Ω) → ℚ) (l : List I) :=
  assigned a (decisions a values score l)

theorem choose_cons (a : Ω) (values : List Ω) (score : Finset I → (I → Ω) → ℚ)
    (i : I) (l : List I) :
    chooseAll a values score (i :: l) =
      if i ∈ l then chooseAll a values score l else
      Function.update (chooseAll a values score l) i (chooseValue a values (fun b =>
        score (insert i l.toFinset) (Function.update (chooseAll a values score l) i b))) := by
  rw [chooseAll,decisions]
  by_cases hi : i ∈ l <;> simp only [hi,if_true,if_false] <;> rfl

variable [Fintype I] [Fintype Ω]

theorem chooseAll_spec (a : Ω) (values : List Ω) (hv : ∀ b, b ∈ values)
    {score : Finset I → (I → Ω) → ℚ} {f : (I → Ω) → ℝ}
    (hs : ∀ s x, (score s x:ℝ) = conditional f s x) (l : List I) :
    Greedy f l.toFinset (chooseAll a values score l) := by
  induction l with
  | nil => simp only [List.toFinset_nil,chooseAll]; exact .start _
  | cons i l ih =>
    rw [List.toFinset_cons,choose_cons]
    split
    next hi =>
      rwa [insert_eq_of_mem (List.mem_toFinset.mpr hi)]
    next hi =>
      apply Greedy.step ih (by simpa using hi)
      intro b
      rw [← hs,← hs,Rat.cast_le]
      exact chooseValue_le a values hv (fun z =>
        score (insert i l.toFinset) (Function.update (chooseAll a values score l) i z)) b

theorem chooseAll_greedy (a : Ω) (values : List Ω) (hv : ∀ b, b ∈ values)
    {score : Finset I → (I → Ω) → ℚ} {f : (I → Ω) → ℝ}
    (hs : ∀ s x, (score s x:ℝ) = conditional f s x) (l : List I) (hl : ∀ i, i ∈ l) :
    Greedy f univ (chooseAll a values score l) := by
  have he : l.toFinset = univ := eq_univ_of_forall (fun i => List.mem_toFinset.mpr (hl i))
  rw [← he]
  exact chooseAll_spec a values hv hs l

def minimizeBits (l : List I) (d : ℕ) (f : (I → Bool) → ℚ) :=
  chooseAll false [false,true] (fun s x =>
    quad l d (fun y => f fun i => if i ∈ s then x i else y i)) l

theorem minimizeBits_spec (l : List I) (hl : ∀ i, i ∈ l) {d : ℕ}
    {f : (I → Bool) → ℚ} {F : (I → Bool) → ℝ}
    (h : ∀ x, (f x:ℝ) = F x) (hd : Local d F) :
    Greedy F univ (minimizeBits l d f) := by
  apply chooseAll_greedy _ _ (by intro b; cases b <;> simp) _ _ hl
  intro s x
  simp only [quad_cast,h,hd.conditional_eq l hl]

theorem minimizeDraws_spec [Nonempty Ω] [Fintype V]
    {A B : V → Ω → Bool} {R : V → V → Bool}
    {U Q : V → Ω → Prop} {C : V → V → Prop}
    (hu : ∀ i y, A i y = true ↔ U i y) (hq : ∀ j y, B j y = true ↔ Q j y)
    (hc : ∀ i j, R i j = true ↔ C i j) (k l : ℕ)
    (a : Ω) (tapes : List Ω) (ht : ∀ b, b ∈ tapes)
    (slots : List I) (hi : ∀ i, i ∈ slots) :
    Greedy (objective U Q C k l) univ
      (chooseAll a tapes (drawScore A B R k l) slots) :=
  chooseAll_greedy a tapes ht (drawScore_cast hu hq hc k l) slots hi

end DetANN
