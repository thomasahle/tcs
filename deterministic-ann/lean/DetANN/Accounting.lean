import DetANN.Routing

/-!
Two kinds of recursive edge, charged separately. Each implicit empty child
has cost zero. At an occupied node count one record and at most l stored
test indices. The same recurrence bounds a query that enters only the
children prescribed by the rule.
-/
noncomputable section
open Finset
open scoped Classical
namespace DetANN

/-- Two remaining depth budgets, F for size steps and C for radius steps. -/
def allowance (l A G F C : ℕ) : ℕ :=
  (l+1) * (2*A+1)^C * (2*G+1)^F

theorem allowance_pos (l A G F C : ℕ) : 0 < allowance l A G F C := by
  unfold allowance
  positivity

theorem allowance_step (l A G F C : ℕ) :
    l+1 + A * allowance l A G (F+1) C + G * allowance l A G F (C+1) ≤
      allowance l A G (F+1) (C+1) := by
  have hh : l+1 ≤ allowance l A G F C * (A+G+1) := by
    unfold allowance
    rw [mul_assoc, mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  calc
    _ ≤ allowance l A G F C * (A+G+1) +
        A * allowance l A G (F+1) C + G * allowance l A G F (C+1) :=
      Nat.add_le_add_right (Nat.add_le_add_right hh _) _
    _ = _ := by unfold allowance; rw [pow_succ, pow_succ]; ring

theorem allowance_population (l A G F C n : ℕ) (hn : 0 < n) :
    l+1 + (A*n) * allowance l A G (F+1) C + (G*n) * allowance l A G F (C+1) ≤
      n * allowance l A G (F+1) (C+1) := by
  apply le_trans _ (Nat.mul_le_mul_left n (allowance_step l A G F C))
  rw [mul_add, mul_add]
  have h := Nat.le_mul_of_pos_left (l+1) hn
  rw [← mul_assoc n A, ← mul_assoc n G, mul_comm n A, mul_comm n G]
  exact Nat.add_le_add_right (Nat.add_le_add_right h _) _

variable {X I : Type*} [Fintype I]

/-- Every stored index contributes to at most k lists, including repeats. -/
theorem sum_children (S : Finset X) (L : I → Finset X) (k : ℕ)
    (hsub : ∀ i, L i ⊆ S)
    (h : ∀ x, branches (fun i => x ∈ L i) ≤ k) :
    ∑ i, (L i).card ≤ k*S.card := by
  calc
    _ = ∑ i, ∑ x ∈ S, if x ∈ L i then 1 else 0 := by
      apply sum_congr rfl
      intro i _
      have he : S.filter (fun x => x ∈ L i) = L i := by
        ext x
        exact mem_filter.trans ⟨And.right, fun hx => ⟨hsub i hx,hx⟩⟩
      rw [← sum_filter, he, sum_const, smul_eq_mul, mul_one]
    _ = ∑ x ∈ S, branches (fun i => x ∈ L i) := by
      rw [sum_comm]
      simp only [branches_eq]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro i _
      by_cases hxi : x ∈ L i <;> simp [hxi]
    _ ≤ ∑ _x ∈ S, k := sum_le_sum (fun x _ => h x)
    _ = _ := by simp [mul_comm]

theorem cost_children (S : Finset X) (L : I → Finset X) (cost : I → ℕ)
    {k u : ℕ} (hsub : ∀ i, L i ⊆ S)
    (h : ∀ x, branches (fun i => x ∈ L i) ≤ k)
    (hc : ∀ i, cost i ≤ (L i).card * u) :
    ∑ i, cost i ≤ (k*S.card)*u := by
  apply (sum_le_sum (fun i _ => hc i)).trans
  rw [← sum_mul]
  exact Nat.mul_le_mul_right u (sum_children S L k hsub h)

theorem branches_le_card (P : I → Prop) : branches P ≤ Fintype.card I := by
  simpa only [branches, card_univ] using card_filter_le univ P

theorem visit_children (P : I → Prop) (cost : I → ℕ) {k u : ℕ}
    (hk : branches P ≤ k) (hc : ∀ i, cost i ≤ u) :
    ∑ i ∈ univ.filter P, cost i ≤ k*u := by
  apply (sum_le_sum (fun i _ => hc i)).trans
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right u hk

end DetANN
