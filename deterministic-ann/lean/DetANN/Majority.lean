import DetANN.BlockGram

/-!
For any query vector, very few blocks can have even one large error.
Each such block contributes a signed witness. A whole batch pays for
its diagonal and same-batch terms, and the remaining cross terms
are small by construction.
-/
noncomputable section
open Finset
open scoped Classical
namespace DetANN.Blocks

variable {I J T X : Type*} [Fintype I] [Fintype J] [Fintype T]
variable {d δ β : ℝ}

structure Gram (u : T × J → X → Vec I) (d β : ℝ) : Prop where
  diag (p : T × J) (x y : X) : |ip (u p x) (u p y)| ≤ 2*Fintype.card J*d
  row {p q : T × J} (hs : p.1 = q.1) (hne : p ≠ q) (x y : X) :
    |ip (u p x) (u q y)| ≤ 3*d
  cross {p q : T × J} (hn : p.1 ≠ q.1) (x y : X) :
    |ip (u p x) (u q y)| ≤ β*d

def orient (v u : Vec I) := if ip v u < 0 then (-1:ℝ) • u else u

theorem orient_value (v u : Vec I) : ip v (orient v u) = |ip v u| := by
  unfold orient
  split
  next h => rw [ip_smul_right,neg_one_mul, abs_of_neg h]
  next h => exact (abs_of_nonneg (le_of_not_gt h)).symm

theorem orient_pair (v x y : Vec I) : |ip (orient v x) (orient v y)| = |ip x y| := by
  unfold orient
  split <;> split <;> simp only [ip_smul_left,ip_smul_right,neg_one_mul,neg_neg,abs_neg]

variable {u : T × J → X → Vec I}

theorem Gram.sum_bound (hg : Gram u d β) (hd : 0 ≤ d) (hb : 0 ≤ β)
    (v : Vec I) (x : T × J → X) (s : Finset (T × J)) :
    sqn (∑ p ∈ s, orient v (u p (x p))) ≤
      s.card * ((s.card:ℝ)*β*d + 5*Fintype.card J*d) := by
  let m := (Fintype.card J:ℝ)
  rw [sqn_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p _
  let f (q : T × J) := (if p.1 = q.1 then 3*d else 0) + (if p = q then 2*m*d else 0)
  have he (q : T × J) :
      ip (orient v (u p (x p))) (orient v (u q (x q))) ≤ β*d + f q := by
    apply (le_abs_self _).trans
    rw [orient_pair]
    by_cases h : p = q
    · subst q
      simp only [f,if_true]
      unfold m
      linarith [hg.diag p (x p) (x p),mul_nonneg hb hd]
    by_cases hr : p.1 = q.1
    · simp only [f,if_pos hr,if_neg h]
      linarith [hg.row hr h (x p) (x q),mul_nonneg hb hd]
    · simpa only [f,if_neg hr,if_neg h,add_zero] using hg.cross hr (x p) (x q)
  apply le_trans (sum_le_sum (fun q _ => he q))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_assoc]
  apply add_le_add_right
  have hn : ∀ q ∈ univ, q ∉ s → 0 ≤ f q := by
    intro q _ _
    unfold f m
    split <;> split <;> positivity
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ s) hn)
  have hh : ∑ q : T × J, (if p.1 = q.1 then 3*d else 0) = m*(3*d) := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp [m]
  unfold f
  rw [sum_add_distrib,hh,sum_ite_eq,if_pos (mem_univ _)]
  unfold m
  exact le_of_eq (by ring)

def reliable (u : T × J → X → Vec I) (v : Vec I) (d δ : ℝ) (p : T × J) :=
  ∀ x, |ip v (u p x)| ≤ δ*d

theorem Gram.most [Nonempty T] [Nonempty J] [Nonempty X]
    (hg : Gram u d β) (hd : 0 < d) (hb : 0 ≤ β) (hb' : β ≤ δ^2/2)
    (hδ : 0 ≤ δ) (ht : 64 ≤ (Fintype.card T:ℝ)*δ^2)
    (v : Vec I) (hv : sqn v = d) :
    let bad := univ.filter (fun p => ¬ reliable u v d δ p)
    2*bad.card < Fintype.card (T × J) := by
  intro bad
  by_contra! h
  have hk : 0 < bad.card := by
    have := Fintype.card_pos (α := T × J)
    omega
  have hkp : (0:ℝ) < bad.card := by exact_mod_cast hk
  have hw (p : T × J) : ∃ x, p ∈ bad → δ*d ≤ |ip v (u p x)| := by
    by_cases hp : p ∈ bad
    · have hh := (mem_filter.mp hp).2
      unfold reliable at hh
      push Not at hh
      obtain ⟨x,hx⟩ := hh
      exact ⟨x,fun _ => hx.le⟩
    · exact ⟨Classical.arbitrary X,fun hh => (hp hh).elim⟩
  choose x hx using hw
  let w := ∑ p ∈ bad, orient v (u p (x p))
  have hl : bad.card * (δ*d) ≤ ip v w := by
    unfold w
    rw [ip_sum_right,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p hp
    rw [orient_value]
    exact hx p hp
  have hh := (pow_le_pow_left₀ (by positivity) hl 2).trans (ip_sq_le v w)
  rw [hv] at hh
  have hu := hh.trans (mul_le_mul_of_nonneg_left (hg.sum_bound hd.le hb v x bad) hd.le)
  have hs : (bad.card:ℝ)*δ^2 ≤ bad.card*β + 5*Fintype.card J := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < bad.card*d^2 by positivity)
    linarith
  have hp : (Fintype.card T:ℝ)*Fintype.card J ≤ 2*bad.card := by
    rw [Fintype.card_prod] at h
    exact_mod_cast h
  have hm : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  linarith [mul_le_mul_of_nonneg_left hb' hkp.le,
    mul_le_mul_of_nonneg_right ht hm.le,mul_le_mul_of_nonneg_right hp (sq_nonneg δ)]

end DetANN.Blocks
