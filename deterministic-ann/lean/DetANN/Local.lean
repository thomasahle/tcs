import DetANN.Conditioning

/-!
A Boolean function has interaction order at most d when it is a
linear combination of terms that each depend on at most d positions.
This definition makes the degree calculation for signs independent
of a particular polynomial representation.
-/
noncomputable section
open Finset
namespace DetANN

variable {I J : Type*}

def Reads (U : Finset I) (f : (I → Bool) → ℝ) :=
  ∀ x y, (∀ i ∈ U, x i = y i) → f x = f y

inductive Local (d : ℕ) : ((I → Bool) → ℝ) → Prop
  | part {U : Finset I} {f : (I → Bool) → ℝ}
      (bound : U.card ≤ d) (reads : Reads U f) : Local d f
  | add {f g : (I → Bool) → ℝ} (hf : Local d f) (hg : Local d g) :
      Local d (fun x => f x + g x)

namespace Local

variable {d e : ℕ} {f g : (I → Bool) → ℝ}

theorem const (r : ℝ) (d : ℕ) : Local (I := I) d (fun _ => r) :=
  .part (U := ∅) (by simp) (fun _ _ _ => rfl)

theorem one (i : I) (r : Bool → ℝ) : Local 1 (fun x => r (x i)) :=
  .part (U := {i}) (by simp) (fun x y h => congrArg r (h i (mem_singleton_self _)))

theorem mono (hf : Local d f) (h : d ≤ e) : Local e f := by
  induction hf with
  | part hu hr => exact .part (hu.trans h) hr
  | add _ _ h₁ h₂ => exact .add h₁ h₂

theorem mul (hf : Local d f) (hg : Local e g) :
    Local (d+e) (fun x => f x * g x) := by
  classical
  induction hf with
  | @part U f hu hr =>
    induction hg with
    | @part V g hv hs =>
      apply Local.part (U := U ∪ V) ((card_union_le _ _).trans (Nat.add_le_add hu hv))
      intro x y he
      dsimp only
      rw [hr x y (fun i hi => he i (mem_union_left _ hi)),
        hs x y (fun i hi => he i (mem_union_right _ hi))]
    | add _ _ h₁ h₂ =>
      simp only [mul_add]
      exact .add h₁ h₂
  | add _ _ h₁ h₂ =>
    simp only [add_mul]
    exact .add h₁ h₂

theorem scale (hf : Local d f) (r : ℝ) : Local d (fun x => f x * r) := by
  simpa only [add_zero] using hf.mul (const r 0)

theorem div (hf : Local d f) (r : ℝ) : Local d (fun x => f x / r) := by
  simpa only [div_eq_mul_inv] using hf.scale r⁻¹

theorem sub (hf : Local d f) (hg : Local d g) :
    Local d (fun x => f x - g x) := by
  simpa only [mul_neg_one,sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem pow (hf : Local d f) (k : ℕ) : Local (d*k) (fun x => f x ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const 1 _
  | succ k ih =>
    rw [Nat.mul_succ]
    simp only [pow_succ]
    exact ih.mul hf

theorem sum (s : Finset J) (F : (I → Bool) → J → ℝ) (h : ∀ i, Local d (fun x => F x i)) :
    Local d (fun x => ∑ i ∈ s, F x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const 0 _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

theorem avg [Fintype J] (F : (I → Bool) → J → ℝ)
    (h : ∀ i, Local d (fun x => F x i)) : Local d (fun x => mean (F x)) :=
  (sum univ F h).div _

theorem fix [DecidableEq I] (hf : Local d f) (s : Finset I) (v : I → Bool) :
    Local d (fun y => f fun i => if i ∈ s then v i else y i) := by
  induction hf with
  | part hu hr =>
    apply Local.part hu
    intro x y he
    exact hr _ _ fun i hi => by simp only [he i hi]
  | add _ _ h₁ h₂ => exact h₁.add h₂

end Local
end DetANN
