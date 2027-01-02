import DetANN.Finite

/-!
Coordinatewise derandomization of a finite product. A trace contains only
choices minimizing the conditional objective at that step. This applies to
both the signs in a family of projections and the draws of the cap cover.
-/
noncomputable section
open Finset
namespace DetANN

variable {ι Ω : Type*} [DecidableEq ι]

def exchange (i : ι) : (Ω × (ι → Ω)) ≃ (Ω × (ι → Ω)) where
  toFun p := (p.2 i, Function.update p.2 i p.1)
  invFun p := (p.2 i, Function.update p.2 i p.1)
  left_inv p := by simp
  right_inv p := by simp

variable [Fintype ι] [Fintype Ω]

def conditional (f : (ι → Ω) → ℝ) (s : Finset ι) (x : ι → Ω) : ℝ :=
  mean fun y : ι → Ω => f fun i => if i ∈ s then x i else y i

@[simp] theorem conditional_start (f : (ι → Ω) → ℝ) (x : ι → Ω) :
    conditional f ∅ x = mean f := by simp [conditional]

@[simp] theorem conditional_end [Nonempty Ω] (f : (ι → Ω) → ℝ) (x : ι → Ω) :
    conditional f univ x = f x := by simp [conditional]

theorem conditional_step [Nonempty Ω] (f : (ι → Ω) → ℝ) (s : Finset ι)
    (x : ι → Ω) (i : ι) (hi : i ∉ s) :
    mean (fun a => conditional f (insert i s) (Function.update x i a)) =
      conditional f s x := by
  let g (p : Ω × (ι → Ω)) := f (fun j => if j ∈ s then x j else p.2 j)
  have he : mean (fun p => g (exchange i p)) = mean g := by
    unfold mean
    rw [Equiv.sum_comp]
  rw [mean_prod_type, mean_prod_type g] at he
  have hc : mean (fun _ : Ω => conditional f s x) = conditional f s x := mean_const _
  refine Eq.trans ?_ (he.trans hc)
  apply mean_congr
  intro a
  apply mean_congr
  intro y
  apply congrArg f
  funext j
  by_cases hj : j = i
  · subst j
    simp [exchange, hi]
  · simp [exchange, hj]

/-- At each step fix one previously unset coordinate to a best value. -/
inductive Greedy (f : (ι → Ω) → ℝ) : Finset ι → (ι → Ω) → Prop
  | start (x : ι → Ω) : Greedy f ∅ x
  | step {s : Finset ι} {x : ι → Ω} {i : ι} (h : Greedy f s x) (hi : i ∉ s)
      (a : Ω) (best : ∀ b : Ω,
        conditional f (insert i s) (Function.update x i a) ≤
          conditional f (insert i s) (Function.update x i b)) :
      Greedy f (insert i s) (Function.update x i a)

variable [Nonempty Ω]

theorem exists_greedy (f : (ι → Ω) → ℝ) (s : Finset ι) :
    ∃ x, Greedy f s x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_, .start (Classical.arbitrary _)⟩
  | @insert i s hi ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨a, _, ha⟩ := exists_min_image (univ : Finset Ω)
      (fun a => conditional f (insert i s) (Function.update x i a)) univ_nonempty
    exact ⟨_, .step hx hi a (fun b => ha b (mem_univ b))⟩

theorem Greedy.bound {f : (ι → Ω) → ℝ} {s : Finset ι} {x : ι → Ω}
    (h : Greedy f s x) : conditional f s x ≤ mean f := by
  induction h with
  | start x => exact (conditional_start _ _).le
  | @step s x i _ hi a best ih =>
    obtain ⟨b, hb⟩ := exists_le_mean (fun b => conditional f (insert i s) (Function.update x i b))
    rw [conditional_step f s x i hi] at hb
    exact (best b).trans (hb.trans ih)

theorem greedy_bound {f : (ι → Ω) → ℝ} {x : ι → Ω}
    (h : Greedy f univ x) : f x ≤ mean f := by
  simpa only [conditional_end] using h.bound

end DetANN
