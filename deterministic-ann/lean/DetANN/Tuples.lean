import DetANN.Finite

/-!
Count good tuples inside a large filter. This argument works with any
relation on indices, including relations containing the diagonal.
-/

noncomputable section
open Finset
open scoped Classical
namespace DetANN

variable {X Y K : Type*} [Fintype X] [Fintype Y] [Fintype K]

theorem mass_card (P : X → Prop) :
    mass P = (Fintype.card {x // P x} : ℝ) / Fintype.card X := by
  rw [mass_eq_count, Fintype.card_subtype]

theorem nonempty_of_mass_pos {P : X → Prop} (hp : 0 < mass P) :
    Nonempty {x // P x} := by
  by_contra h
  haveI : IsEmpty {x // P x} := not_nonempty_iff.mp h
  simp [mass_card] at hp

theorem mass_injection [Nonempty X] [Nonempty Y]
    (P : X → Prop) (Q : Y → Prop)
    (f : X → Y) (hf : Function.Injective f) (h : ∀ x, P x → Q (f x)) :
    ((Fintype.card X : ℝ) / Fintype.card Y) * mass P ≤ mass Q := by
  let g : {x // P x} → {y // Q y} := fun x => ⟨f x, h _ x.property⟩
  have hg : Function.Injective g := fun _ _ he => Subtype.ext (hf (congrArg Subtype.val he))
  have hc : (Fintype.card {x // P x} : ℝ) ≤ Fintype.card {y // Q y} := by
    exact_mod_cast Fintype.card_le_of_injective g hg
  have hX : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  rw [mass_card, mass_card, div_mul_div_comm, mul_comm (Fintype.card Y : ℝ),
    mul_div_mul_left _ _ hX.ne']
  exact div_le_div_of_nonneg_right hc (by positivity)

def pairs (R : X → X → Prop) : ℝ := mass (fun p : X × X => R p.1 p.2)

theorem pairs_nonneg (R : X → X → Prop) : 0 ≤ pairs R := mass_nonneg _

theorem pairs_mean (R : X → X → Prop) :
    pairs R = mean (fun x => mean fun y => mark (R x y)) :=
  mean_prod_type _

theorem pairs_restrict [Nonempty X] (R : X → X → Prop)
    (P : X → Prop) [Nonempty {x // P x}] :
    mass P ^ 2 * pairs (fun x y : {x // P x} => R x.val y.val) ≤ pairs R := by
  let S := {x // P x}
  let f : S × S → X × X := fun p => (p.1.val,p.2.val)
  have hi : Function.Injective f := by
    intro x y he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  have h := mass_injection (fun x : S × S => R x.1.val x.2.val)
    (fun p : X × X => R p.1 p.2) f hi (fun _ hx => hx)
  rw [Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul] at h
  rw [mass_card, div_pow, sq, sq]
  exact h

def clean (R : X → X → Prop) (t : K → X) : Prop :=
  ∀ i j, i ≠ j → ¬ R (t i) (t j)

theorem clean_fraction [Nonempty X] [DecidableEq K] (R : X → X → Prop) :
    1 - (Fintype.card K : ℝ)^2 * pairs R ≤ mass (clean (K := K) R) := by
  let E (i j : K) (t : K → X) := i ≠ j ∧ R (t i) (t j)
  have single (i j : K) : mass (E i j) ≤ pairs R := by
    by_cases h : i = j
    · simp [E, h, mass, mark, mean, pairs_nonneg]
    · have h' := mean_pi_two h (fun x y => mark (R x y))
      rw [pairs_mean]
      apply le_of_eq
      simpa only [E, mass, ne_eq, h, not_false_eq_true, true_and] using h'
  have union :
      mass (fun t : K → X => ¬ clean R t) ≤ (Fintype.card K : ℝ)^2 * pairs R := by
    calc
      _ ≤ mass (fun t => ∃ i ∈ (univ : Finset K), ∃ j ∈ (univ : Finset K), E i j t) := by
        apply mass_mono
        intro t ht
        by_contra! h
        exact ht (fun i j hij hr => h i (mem_univ i) j (mem_univ j) ⟨hij, hr⟩)
      _ ≤ ∑ i, mass (fun t => ∃ j ∈ (univ : Finset K), E i j t) :=
        mass_union univ (fun i t => ∃ j ∈ (univ : Finset K), E i j t)
      _ ≤ ∑ _i : K, ∑ _j : K, pairs R := by
        apply sum_le_sum
        intro i _
        exact (mass_union univ (E i)).trans (sum_le_sum fun j _ => single i j)
      _ = _ := by simp [sq, mul_assoc]
  rw [mass_not] at union
  linarith

theorem clean_inside [Nonempty X] [DecidableEq K]
    (P : X → Prop) (R : X → X → Prop)
    {r : ℝ} (hr : 0 < r) (hsize : r ≤ mass P)
    (hbad : (Fintype.card K : ℝ)^2 * pairs R ≤ r^2/2) :
    r ^ Fintype.card K / 2 ≤
      mass (fun t : K → X => clean R t ∧ ∀ i, P (t i)) := by
  let S := {x // P x}
  haveI : Nonempty S := nonempty_of_mass_pos (hr.trans_le hsize)
  let R' (x y : S) := R x.val y.val
  have hsub : mass P ^ 2 * pairs R' ≤ pairs R := pairs_restrict R P
  have hscaled : (Fintype.card K : ℝ)^2 * pairs R' ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ (pow_pos (hr.trans_le hsize) 2)
    calc
      _ = (Fintype.card K : ℝ)^2 * (mass P ^ 2 * pairs R') := by ring
      _ ≤ (Fintype.card K : ℝ)^2 * pairs R :=
        mul_le_mul_of_nonneg_left hsub (sq_nonneg _)
      _ ≤ _ := hbad.trans (by nlinarith [mass_nonneg P])
  have hg : 1/2 ≤ mass (clean (K := K) R') :=
    (show (1:ℝ)/2 ≤ 1 - (Fintype.card K : ℝ)^2 * pairs R' by linarith).trans
      (clean_fraction R')
  let f (t : K → S) (i : K) : X := (t i).val
  have hi : Function.Injective f := fun _ _ h => funext (fun i => Subtype.ext (congrFun h i))
  have h := mass_injection (clean R') (fun t : K → X => clean R t ∧ ∀ i, P (t i)) f hi
    (fun t ht => ⟨ht, fun i => (t i).property⟩)
  rw [Fintype.card_fun, Fintype.card_fun, Nat.cast_pow, Nat.cast_pow, ← div_pow] at h
  apply le_trans _ h
  change _ ≤ ((Fintype.card S : ℝ) / Fintype.card X) ^ Fintype.card K * _
  rw [div_eq_mul_one_div]
  rw [mass_card] at hsize
  exact mul_le_mul (pow_le_pow_left₀ hr.le hsize _) hg (by norm_num) (by positivity)

end DetANN
