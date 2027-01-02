import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
Finite uniform averages. Every sample has a separate index, so these results
also apply to multisets, with the intended multiplicity.
-/

noncomputable section
open Finset
open scoped Classical

namespace DetANN

def mark (p : Prop) : ℝ := if p then 1 else 0

@[simp] theorem mark_of_true {p : Prop} (hp : p) : mark p = 1 := if_pos hp
@[simp] theorem mark_of_false {p : Prop} (hp : ¬ p) : mark p = 0 := if_neg hp

theorem mark_nonneg (p : Prop) : 0 ≤ mark p := by unfold mark; split <;> norm_num

theorem mark_le_one (p : Prop) : mark p ≤ 1 := by unfold mark; split <;> norm_num

theorem mark_mono {p q : Prop} (h : p → q) : mark p ≤ mark q := by
  by_cases hp : p
  · rw [mark_of_true hp, mark_of_true (h hp)]
  · rw [mark_of_false hp]
    exact mark_nonneg _

theorem mark_and (p q : Prop) : mark (p ∧ q) = mark p * mark q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [mark, hp, hq]

theorem mark_not (p : Prop) : mark (¬p) = 1 - mark p := by
  by_cases hp : p <;> simp [mark, hp]

theorem mark_union {ι : Type*} (s : Finset ι) (p : ι → Prop) :
    mark (∃ i ∈ s, p i) ≤ ∑ i ∈ s, mark (p i) := by
  by_cases h : ∃ i ∈ s, p i
  · rw [mark_of_true h]
    obtain ⟨i, hi, hpi⟩ := h
    simpa [hpi] using single_le_sum (f := fun j => mark (p j))
      (fun j _ => mark_nonneg (p j)) hi
  · rw [mark_of_false h]
    exact sum_nonneg fun i _ => mark_nonneg _

variable {Ω ι κ : Type*} [Fintype Ω]

def mean (f : Ω → ℝ) : ℝ := (∑ x, f x) / Fintype.card Ω

def mass (P : Ω → Prop) : ℝ := mean fun x => mark (P x)

theorem mean_mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

theorem mean_nonneg {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ mean f :=
  div_nonneg (sum_nonneg fun x _ => h x) (by positivity)

theorem mean_congr {f g : Ω → ℝ} (h : ∀ x, f x = g x) :
    mean f = mean g := congrArg mean (funext h)

@[simp] theorem mean_const [Nonempty Ω] (r : ℝ) :
    mean (fun _ : Ω => r) = r := by
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  simp only [mean, sum_const, card_univ, nsmul_eq_mul]
  field_simp

@[simp] theorem mean_zero : mean (fun _ : Ω => 0) = 0 := by simp [mean]

theorem mean_add (f g : Ω → ℝ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  simp only [mean, sum_add_distrib, add_div]

theorem mean_sub (f g : Ω → ℝ) :
    mean (fun x => f x - g x) = mean f - mean g := by
  simp only [mean, sum_sub_distrib, sub_div]

theorem mean_scale (r : ℝ) (f : Ω → ℝ) :
    mean (fun x => r * f x) = r * mean f := by
  simp only [mean, ← mul_sum, mul_div_assoc]

theorem mean_mul_const (f : Ω → ℝ) (r : ℝ) :
    mean (fun x => f x * r) = mean f * r := by
  unfold mean
  rw [← sum_mul, div_mul_eq_mul_div]

theorem mean_sum (s : Finset ι) (f : Ω → ι → ℝ) :
    mean (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, mean fun x => f x i := by
  unfold mean
  rw [sum_comm]
  simp only [div_eq_mul_inv, sum_mul]

theorem mean_comm [Fintype ι] (f : Ω → ι → ℝ) :
    mean (fun x => mean (f x)) = mean (fun i => mean fun x => f x i) := by
  unfold mean
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm, mul_right_comm]

theorem mass_nonneg (P : Ω → Prop) : 0 ≤ mass P :=
  mean_nonneg fun x => mark_nonneg (P x)

theorem mass_le_one [Nonempty Ω] (P : Ω → Prop) : mass P ≤ 1 := by
  exact (mean_mono (fun x => mark_le_one (P x))).trans_eq (mean_const _)

theorem mass_mono {P Q : Ω → Prop} (h : ∀ x, P x → Q x) : mass P ≤ mass Q :=
  mean_mono fun x => mark_mono (h x)

theorem mass_union (s : Finset ι) (P : ι → Ω → Prop) :
    mass (fun x => ∃ i ∈ s, P i x) ≤ ∑ i ∈ s, mass (P i) := by
  apply (mean_mono (fun x => mark_union s (fun i => P i x))).trans_eq
  exact mean_sum s (fun x i => mark (P i x))

theorem mass_not [Nonempty Ω] (P : Ω → Prop) :
    mass (fun x => ¬ P x) = 1 - mass P := by
  simp_rw [mass, mark_not, mean_sub, mean_const]

theorem mass_eq_count (P : Ω → Prop) :
    mass P = ((univ.filter P).card : ℝ) / Fintype.card Ω := by
  simp [mass, mean, mark, sum_boole]

theorem markov {f : Ω → ℝ} (hf : ∀ x, 0 ≤ f x)
    {P : Ω → Prop} {b : ℝ} (hp : ∀ x, P x → b ≤ f x) :
    b * mass P ≤ mean f := by
  unfold mass
  rw [← mean_scale]
  apply mean_mono
  intro x
  by_cases hx : P x
  · simpa [hx] using hp x hx
  · simpa [hx] using hf x

theorem exists_le_mean [Nonempty Ω] (f : Ω → ℝ) : ∃ x, f x ≤ mean f := by
  obtain ⟨x, _, hx⟩ := exists_min_image (univ : Finset Ω) f univ_nonempty
  refine ⟨x, ?_⟩
  have h := mean_mono (f := fun _ : Ω => f x) (g := f) fun y => hx y (mem_univ _)
  simpa only [mean_const] using h

theorem exists_lt_of_mean_lt [Nonempty Ω] {f : Ω → ℝ} {a : ℝ}
    (h : mean f < a) : ∃ x, f x < a := by
  obtain ⟨x, hx⟩ := exists_le_mean f
  exact ⟨x, hx.trans_lt h⟩

theorem mean_pi_prod [Fintype ι] [DecidableEq ι] (f : ι → Ω → ℝ) :
    mean (fun x : ι → Ω => ∏ i, f i (x i)) = ∏ i, mean (f i) := by
  unfold mean
  rw [← Fintype.prod_sum f, prod_div_distrib, prod_const, card_univ,
    Fintype.card_fun, Nat.cast_pow]

theorem mean_prod_type [Fintype ι] (f : Ω × ι → ℝ) :
    mean f = mean (fun x => mean fun i => f (x,i)) := by
  unfold mean
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  simp only [div_eq_mul_inv, ← sum_mul, mul_inv_rev, mul_assoc]

theorem mean_pi_one [Fintype ι] [DecidableEq ι] [Nonempty Ω]
    (i : ι) (f : Ω → ℝ) :
    mean (fun x : ι → Ω => f (x i)) = mean f := by
  have h := mean_pi_prod (ι := ι) (Ω := Ω)
    (fun j y => if j = i then f y else 1)
  have he (j : ι) :
      mean (fun y => if j = i then f y else 1) = if j = i then mean f else 1 := by
    by_cases hj : j = i <;> simp [hj]
  simp_rw [he] at h
  simpa using h

theorem mean_pi_pair [Fintype ι] [DecidableEq ι] [Nonempty Ω]
    {i j : ι} (hij : i ≠ j) (f g : Ω → ℝ) :
    mean (fun x : ι → Ω => f (x i) * g (x j)) = mean f * mean g := by
  have h := mean_pi_prod (ι := ι) (Ω := Ω)
    (fun l y => (if l = i then f y else 1) * (if l = j then g y else 1))
  have he (l : ι) :
      mean (fun y => (if l = i then f y else 1) * (if l = j then g y else 1)) =
      (if l = i then mean f else 1) * (if l = j then mean g else 1) := by
    by_cases hi : l = i
    · simp [hi, hij]
    · by_cases hj : l = j <;> simp [hi, hj, Ne.symm hij]
  simp_rw [he] at h
  simp only [prod_mul_distrib] at h
  simpa using h

theorem mean_pi_two [Fintype ι] [DecidableEq ι] [Nonempty Ω]
    {i j : ι} (hij : i ≠ j) (f : Ω → Ω → ℝ) :
    mean (fun x : ι → Ω => f (x i) (x j)) = mean (fun a => mean (f a)) := by
  let g (a b : Ω) := if b = a then (1:ℝ) else 0
  have repr (x y : Ω) : f x y = ∑ a, g a x * f a y := by simp [g]
  calc
    _ = mean (fun x : ι → Ω => ∑ a, g a (x i) * f a (x j)) :=
        mean_congr fun x => repr (x i) (x j)
    _ = ∑ a, mean (g a) * mean (f a) := by
        rw [mean_sum]
        exact sum_congr rfl fun a _ => mean_pi_pair hij (g a) (f a)
    _ = _ := by
      have hm (a : Ω) : mean (g a) = (Fintype.card Ω : ℝ)⁻¹ := by simp [mean, g]
      simp only [hm, ← mul_sum]
      rw [mul_comm, ← div_eq_mul_inv]
      rfl

end DetANN
