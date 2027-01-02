import DetANN.Tuples
import DetANN.CapBounds

/-!
Oversized caps are bounded before selecting a multiset of filters.
A vector of squared norm at most one is allowed. In particular omitted
indices may be represented by zero when the update threshold is positive.
-/

noncomputable section
open Real Finset
open scoped Classical
namespace DetANN

variable {ι Ω X K : Type*} [Fintype ι] [Fintype Ω] [Fintype X] [Fintype K]

def corr (x : X → Vec ι) (ξ : ℝ) (i j : X) := ξ < ip (x i) (x j)

omit [Fintype X] in
theorem clean_sum (x : X → Vec ι) (hx : ∀ i, sqn (x i) ≤ 1) {ξ : ℝ}
    (hξ : 0 ≤ ξ) (t : K → X) (ht : clean (corr x ξ) t) :
    sqn (∑ i, x (t i)) ≤ (Fintype.card K : ℝ) * (1 + (Fintype.card K : ℝ) * ξ) := by
  rw [sqn_sum]
  calc
    _ ≤ ∑ i : K, ∑ j : K, ((if j = i then 1 else 0 : ℝ) + ξ) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      by_cases h : j = i
      · subst j
        rw [if_pos rfl, ip_self]
        exact (hx _).trans (by linarith)
      · rw [if_neg h, zero_add]
        exact le_of_not_gt (ht i j (Ne.symm h))
    _ = _ := by simp [sum_add_distrib]; ring

omit [Fintype X] in
theorem tuple_tail {G : Ω → Vec ι} (hG : Upper G)
    {x : X → Vec ι} (hx : ∀ i, sqn (x i) ≤ 1)
    {ξ u : ℝ} (hξ : 0 ≤ ξ) (hu : 0 ≤ u) [Nonempty K] (t : K → X) :
    mass (fun s => clean (corr x ξ) t ∧ ∀ i, hit G (x (t i)) u s)
      ≤ exp (-((Fintype.card K : ℝ) * u^2 / (2*(1+Fintype.card K * ξ)))) := by
  have hk : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  by_cases ht : clean (corr x ξ) t
  · have hs := clean_sum x hx hξ t ht
    have h := upper_scaled hG (∑ i, x (t i)) (mul_nonneg hk.le hu) (by positivity) hs
    have he : ((Fintype.card K : ℝ) * u)^2 /
        (2 * (Fintype.card K * (1 + Fintype.card K * ξ))) =
        Fintype.card K * u^2 / (2 * (1 + Fintype.card K * ξ)) := by
      have hh : 0 < 1 + (Fintype.card K : ℝ) * ξ := by positivity
      field_simp
    rw [he] at h
    apply le_trans _ h
    apply mass_mono
    intro s hh
    unfold hit
    rw [ip_sum_right]
    simpa using sum_le_sum (s := (univ : Finset K))
      (f := fun _ => u) (g := fun i => ip (G s) (x (t i))) fun i _ => hh.2 i
  · simpa [ht, mass, mark, mean] using (exp_pos (-((Fintype.card K : ℝ) * u^2 /
        (2*(1+Fintype.card K * ξ))))).le

def deleted (G : Ω → Vec ι) (x : X → Vec ι) (u r : ℝ) (s : Ω) : Prop :=
  r < mass (fun i => hit G (x i) u s)

/-- The finite deletion inequality, with no asymptotic notation. -/
theorem deletion [Nonempty X] [Nonempty K] [DecidableEq K]
    {G : Ω → Vec ι} (hG : Upper G)
    {x : X → Vec ι} (hx : ∀ i, sqn (x i) ≤ 1)
    {ξ u r : ℝ} (hξ : 0 ≤ ξ) (hu : 0 ≤ u) (hr : 0 < r)
    (hbad : (Fintype.card K : ℝ)^2 * pairs (corr x ξ) ≤ r^2/2) :
    mass (deleted G x u r) ≤
      exp (-(Fintype.card K * u^2 / (2*(1+Fintype.card K * ξ)))) /
        (r ^ Fintype.card K / 2) := by
  let P (s : Ω) (t : K → X) := clean (corr x ξ) t ∧ ∀ i, hit G (x (t i)) u s
  rw [le_div_iff₀ (by positivity), mul_comm]
  calc
    _ ≤ mean (fun s => mass (P s)) := by
      refine markov (fun _ => mass_nonneg _) ?_
      intro s hs
      exact clean_inside (fun i => hit G (x i) u s) (corr x ξ) hr (le_of_lt hs) hbad
    _ = mean (fun t => mass (fun s => P s t)) := mean_comm (fun s t => mark (P s t))
    _ ≤ _ := (mean_mono (fun t => tuple_tail hG hx hξ hu t)).trans_eq (mean_const _)

/-- A deleted centre can be kept as a dummy, with both filters empty. -/
theorem mass_survives (A B D : Ω → Prop) :
    mass (fun s => A s ∧ B s) - mass D ≤
      mass (fun s => (A s ∧ ¬ D s) ∧ (B s ∧ ¬ D s)) := by
  unfold mass
  rw [← mean_sub]
  apply mean_mono
  intro s
  by_cases hd : D s
  · simpa [mark, hd] using sub_nonpos.mpr (mark_le_one (A s ∧ B s))
  · simp only [hd, not_false_eq_true, and_true, mark_of_false (not_false : ¬ False), sub_zero, le_refl]

omit [Fintype Ω] in
theorem survivor_load (G : Ω → Vec ι) (x : X → Vec ι)
    (u : ℝ) {r : ℝ} (hr : 0 ≤ r) (s : Ω) :
    mass (fun i => hit G (x i) u s ∧ ¬ deleted G x u r s) ≤ r := by
  by_cases hd : deleted G x u r s
  · simpa [hd, mass, mean, mark] using hr
  · simpa only [hd, not_false_eq_true, and_true] using (le_of_not_gt hd :
      mass (fun i => hit G (x i) u s) ≤ r)

end DetANN
