import Std.Tactic

namespace FiniteProbability

/-- The number of elements of a list satisfying a Boolean predicate. -/
def count {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + count p xs

@[simp] theorem count_nil {α : Type} (p : α → Bool) : count p [] = 0 := by
  rfl

@[simp] theorem count_cons {α : Type} (p : α → Bool) (x : α) (xs : List α) :
    count p (x :: xs) = (if p x then 1 else 0) + count p xs := by
  rfl

theorem count_le_length {α : Type} (p : α → Bool) (xs : List α) :
    count p xs ≤ xs.length := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
    simp [count]
    split <;> omega

theorem count_union_le {α : Type} (p q : α → Bool) (xs : List α) :
    count (fun x => p x || q x) xs ≤ count p xs + count q xs := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
    simp only [count_cons, List.length_cons]
    by_cases hp : p x = true <;> by_cases hq : q x = true <;>
      simp [hp, hq] at * <;> omega

/-- If every element accepted by `p` is also accepted by `q`, then the
corresponding finite counts are ordered. -/
theorem count_mono {α : Type} (p q : α → Bool) (xs : List α)
    (h : ∀ x, p x = true → q x = true) :
    count p xs ≤ count q xs := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
    simp only [count_cons]
    by_cases hp : p x = true
    · have hq : q x = true := h x hp
      simpa [hp, hq] using ih
    · simp only [hp, ↓reduceIte, Nat.zero_add]
      by_cases hq : q x = true
      · simp [hq]
        omega
      · simp [hq]
        exact ih

end FiniteProbability
