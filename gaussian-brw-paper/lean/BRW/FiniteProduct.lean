import BRW.PaleyZygmund
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
namespace GaussianBRW

variable {α β : Type*} [Fintype α] [Fintype β]

/-- The subtype of a product event is canonically equivalent to the product
of the two event subtypes. -/
def eventProdEquiv (e : α → Prop) (f : β → Prop)
    [DecidablePred e] [DecidablePred f] :
    {p : α × β // e p.1 ∧ f p.2} ≃ ({a : α // e a} × {b : β // f b}) where
  toFun p := ⟨⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩⟩
  invFun p := ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

theorem card_event_prod (e : α → Prop) (f : β → Prop)
    [DecidablePred e] [DecidablePred f] :
    Fintype.card {p : α × β // e p.1 ∧ f p.2} =
      Fintype.card {a : α // e a} * Fintype.card {b : β // f b} := by
  rw [Fintype.card_congr (eventProdEquiv e f)]
  exact Fintype.card_prod _ _

/-- Uniform finite probabilities multiply on independent product coordinates. -/
theorem finiteProbability_prod (e : α → Prop) (f : β → Prop)
    [DecidablePred e] [DecidablePred f]
    (hα : Fintype.card α ≠ 0) (hβ : Fintype.card β ≠ 0) :
    finiteProbability (Ω := α × β) (fun p ↦ e p.1 ∧ f p.2) =
      finiteProbability e * finiteProbability f := by
  classical
  have hprod : Fintype.card (α × β) ≠ 0 := by
    simpa [Fintype.card_prod] using mul_ne_zero hα hβ
  rw [finiteProbability_eq_card_div (Ω := α × β) _ hprod]
  rw [finiteProbability_eq_card_div e hα,
      finiteProbability_eq_card_div f hβ]
  rw [card_event_prod]
  norm_num [Fintype.card_prod]
  field_simp

end GaussianBRW
