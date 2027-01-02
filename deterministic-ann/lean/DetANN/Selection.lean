import DetANN.Conditioning

/-!
Select a family by conditional expectation. We prove that every complete
greedy trace covers all requested ordered pairs and obeys both degree
bounds, under the explicit scalar inequality on the objective.
-/
noncomputable section
open Finset
open scoped Classical
namespace DetANN

variable {V Ω T : Type*} [Fintype V] [Fintype Ω] [Fintype T]

def degree (P : Ω → Prop) (s : T → Ω) : ℕ := (univ.filter (fun i => P (s i))).card

def missed (P : Ω → Prop) (s : T → Ω) := ∀ i, ¬ P (s i)

def charge (P : Ω → Prop) (k : ℕ) (s : T → Ω) :=
  (2:ℝ) ^ degree P s / (2:ℝ)^k

omit [Fintype Ω] in
theorem charge_nonneg (P : Ω → Prop) (k : ℕ) (s : T → Ω) : 0 ≤ charge P k s := by
  unfold charge
  positivity

theorem mark_forall (P : T → Prop) :
    mark (∀ i, P i) = ∏ i, mark (P i) := by
  by_cases h : ∀ i, P i
  · simp [h]
  · rw [mark_of_false h]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (mark_of_false hi)).symm

omit [Fintype Ω] in
theorem charge_prod (P : Ω → Prop) (s : T → Ω) :
    (2:ℝ) ^ degree P s = ∏ i : T, (1 + mark (P (s i))) := by
  rw [degree, ← prod_const]
  rw [prod_filter]
  apply prod_congr rfl
  intro i _
  by_cases h : P (s i) <;> norm_num [h]

theorem miss_mean [DecidableEq T] [Nonempty Ω] (P : Ω → Prop) :
    mass (missed (T := T) P) = (1-mass P)^Fintype.card T := by
  simp only [mass, missed, mark_forall]
  rw [mean_pi_prod (f := fun (_:T) y => mark (¬ P y))]
  rw [prod_const, card_univ]
  exact congrArg (· ^ Fintype.card T) (mass_not P)

theorem charge_mean [DecidableEq T] [Nonempty Ω] (P : Ω → Prop) (k : ℕ) :
    mean (charge (T := T) P k) = (1+mass P)^Fintype.card T / (2:ℝ)^k := by
  unfold charge
  simp only [div_eq_mul_inv, charge_prod]
  rw [mean_mul_const, mean_pi_prod (f := fun (_ : T) y => 1 + mark (P y))]
  rw [prod_const, card_univ, mean_add, mean_const]
  rfl

def objective (A B : V → Ω → Prop) (R : V → V → Prop) (k l : ℕ) (s : T → Ω) :=
  (∑ x, ∑ y, mark (R x y ∧ missed (fun z => A x z ∧ B y z) s)) +
    (∑ x, charge (A x) k s) + ∑ y, charge (B y) l s

structure Selected (A B : V → Ω → Prop) (R : V → V → Prop) (k l : ℕ) (s : T → Ω) : Prop where
  cover (x y : V) : R x y → ∃ i, A x (s i) ∧ B y (s i)
  updates (x : V) : degree (A x) s < k
  queries (y : V) : degree (B y) s < l

omit [Fintype Ω] in
theorem degree_of_charge_lt {P : Ω → Prop} {s : T → Ω} {k : ℕ}
    (h : charge P k s < 1) : degree P s < k := by
  by_contra! hle
  have hh : (2:ℝ)^k ≤ 2^degree P s := pow_le_pow_right₀ (by norm_num) hle
  unfold charge at h
  rw [div_lt_iff₀ (by positivity), one_mul] at h
  exact h.not_ge hh

omit [Fintype Ω] in
theorem selected_of_lt {A B : V → Ω → Prop} {R : V → V → Prop} {k l : ℕ} {s : T → Ω}
    (h : objective A B R k l s < 1) : Selected A B R k l s := by
  let f (x y : V) := mark (R x y ∧ missed (fun z => A x z ∧ B y z) s)
  have f0 (x y : V) : 0 ≤ f x y := mark_nonneg _
  have f1 (x : V) : 0 ≤ ∑ y, f x y := sum_nonneg fun _ _ => f0 _ _
  have f2 : 0 ≤ ∑ x, ∑ y, f x y := sum_nonneg fun _ _ => f1 _
  have a0 : 0 ≤ ∑ x, charge (A x) k s := sum_nonneg fun _ _ => charge_nonneg _ _ _
  have b0 : 0 ≤ ∑ y, charge (B y) l s := sum_nonneg fun _ _ => charge_nonneg _ _ _
  change (∑ x, ∑ y, f x y) + _ + _ < 1 at h
  constructor
  · intro x y hr
    by_contra! hmiss
    have hm : missed (fun z => A x z ∧ B y z) s := by
      intro i hi
      exact hmiss i hi.1 hi.2
    have he : f x y = 1 := mark_of_true ⟨hr, hm⟩
    have hy := single_le_sum (f := f x) (fun _ _ => f0 _ _) (mem_univ y)
    have hx := single_le_sum (f := fun x => ∑ y, f x y) (fun _ _ => f1 _) (mem_univ x)
    linarith
  · intro x
    apply degree_of_charge_lt
    have he := single_le_sum (f := fun x => charge (A x) k s)
      (fun _ _ => charge_nonneg _ _ _) (mem_univ x)
    linarith
  · intro y
    apply degree_of_charge_lt
    have he := single_le_sum (f := fun y => charge (B y) l s)
      (fun _ _ => charge_nonneg _ _ _) (mem_univ y)
    linarith

def budget (H n k l : ℕ) (p a b : ℝ) :=
  (H:ℝ)^2 * (1-p)^n + H * ((1+a)^n / (2:ℝ)^k) + H * ((1+b)^n / (2:ℝ)^l)

theorem objective_mean [DecidableEq T] [Nonempty Ω] (A B : V → Ω → Prop)
    (R : V → V → Prop) (k l : ℕ) {p a b : ℝ} (hp : p ≤ 1)
    (hj : ∀ x y, R x y → p ≤ mass (fun z => A x z ∧ B y z))
    (ha : ∀ x, mass (A x) ≤ a) (hb : ∀ y, mass (B y) ≤ b) :
    mean (objective (T := T) A B R k l) ≤ budget (Fintype.card V) (Fintype.card T) k l p a b := by
  have deg (P : V → Ω → Prop) (m : ℕ) (c : ℝ) (hc : ∀ i, mass (P i) ≤ c) :
      mean (fun s : T → Ω => ∑ i, charge (P i) m s) ≤
        (Fintype.card V : ℝ) * ((1+c)^Fintype.card T / (2:ℝ)^m) := by
    rw [mean_sum, ← card_univ, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro i _
    rw [charge_mean]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (by linarith [mass_nonneg (P i)]) (by linarith [hc i]) _
  unfold objective budget
  rw [mean_add, mean_add]
  refine add_le_add (add_le_add ?_ (deg A k a ha)) (deg B l b hb)
  rw [mean_sum]
  calc
    _ ≤ ∑ _x : V, ∑ _y : V, (1-p)^Fintype.card T := by
      apply sum_le_sum
      intro x _
      rw [mean_sum]
      apply sum_le_sum
      intro y _
      by_cases hr : R x y
      · simp only [hr, true_and]
        change mass (missed (T := T) (fun z => A x z ∧ B y z)) ≤ _
        rw [miss_mean]
        exact pow_le_pow_left₀ (sub_nonneg.mpr (mass_le_one _))
          (sub_le_sub_left (hj x y hr) 1) _
      · simp only [hr, false_and, mark_of_false (not_false : ¬ False), mean_zero]
        exact pow_nonneg (sub_nonneg.mpr hp) _
    _ = _ := by simp [sq, mul_assoc]

theorem select [DecidableEq T] [Nonempty Ω] (A B : V → Ω → Prop) (R : V → V → Prop)
    (k l : ℕ) {p a b : ℝ} (hp : p ≤ 1)
    (hj : ∀ x y, R x y → p ≤ mass (fun z => A x z ∧ B y z))
    (ha : ∀ x, mass (A x) ≤ a) (hb : ∀ y, mass (B y) ≤ b)
    (h : budget (Fintype.card V) (Fintype.card T) k l p a b < 1) :
    ∃ s : T → Ω, Greedy (objective A B R k l) univ s ∧ Selected A B R k l s := by
  obtain ⟨s, hs⟩ := exists_greedy (objective (T := T) A B R k l) univ
  exact ⟨s, hs, selected_of_lt ((greedy_bound hs).trans_lt
    ((objective_mean A B R k l hp hj ha hb).trans_lt h))⟩

end DetANN
