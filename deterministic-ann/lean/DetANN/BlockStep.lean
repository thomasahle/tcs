import DetANN.Majority
import DetANN.Tournament

/-!
A Hamming restriction level. Good blocks estimate *every* data
distance of this query to additive error δd after rescaling.
The same estimates suffice to compare all nominated answers.
-/
open Finset
namespace DetANN.Blocks

variable {K J T X : Type*} [Fintype K] [Fintype J] [AddCommGroup J] [DecidableEq J]

def price (P : X → K × J → Bool) (h : K × T → J) (q : K × J → Bool) (p : T × J) (x : X) :=
  hamming (restrict h p (P x)) (restrict h p q)

def combine (P : X → K × J → Bool) (h : K × T → J) (q : K × J → Bool)
    (fallback : X) (candidate : T × J → X) (l : List (T × J)) (height : ℕ) :=
  play fallback candidate (price P h q) height l

noncomputable section

omit [AddCommGroup J] [DecidableEq J] in
theorem sign_ip (x y : J → Bool) : ip (signs x) (signs y) =
    (Fintype.card J:ℝ) - 2*hamming x y := by
  have he (j : J) : bitSign (x j)*bitSign (y j) =
      1-2*(↑(if x j = y j then 0 else 1 : ℕ):ℝ) := by
    cases hx : x j <;> cases hy : y j <;> norm_num [bitSign,hx,hy]
  simp only [ip,signs,he,hamming,Nat.cast_sum,mul_sum,sum_sub_distrib,
    sum_const,card_univ,nsmul_eq_mul,mul_one]

omit [Fintype K] in
theorem weight_sum (j u : J) (f : J → ℝ) :
    ∑ a, (weight j u a:ℝ) * f a = Fintype.card J * f (j+u) - ∑ a, f a := by
  simp [weight,apply_ite Rat.cast,sub_mul,ite_mul,sum_sub_distrib]

theorem dist_ip (x q : K × J → Bool) (h : K × T → J) (p : T × J) :
    ip (signs q) (errorVec h p x) =
      2*((hamming x q:ℝ) - Fintype.card J * hamming (restrict h p x) (restrict h p q)) := by
  have he : ip (signs q) (errorVec h p x) =
      Fintype.card J * ip (signs (restrict h p x)) (signs (restrict h p q)) -
        ip (signs x) (signs q) := by
    rw [ip_comm]
    unfold ip
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type (f := fun z : K × J => signs x z * signs q z),
      mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    simp only [signs,errorVec,restrict,mul_assoc]
    exact weight_sum p.2 (h (k,p.1)) (fun a => bitSign (x (k,a))*bitSign (q (k,a)))
  rw [he,sign_ip,sign_ip,Fintype.card_prod,Nat.cast_mul]
  ring

variable [Fintype X] [Nonempty X] [Fintype T] [Nonempty T] [DecidableEq T] [DecidableEq K]
variable {δ β c η : ℝ} {α : ℚ}

structure Adequate (K J T X : Type*) [Fintype K] [Fintype J] [Fintype T] [Fintype X]
    (α : ℚ) (β δ : ℝ) : Prop where
  rows : 0 < Fintype.card K
  tests : Bounds K J T X α β
  nonneg : 0 ≤ β
  slack : β ≤ δ^2/2
  tol : 0 ≤ δ
  batches : 64 ≤ (Fintype.card T:ℝ)*δ^2

theorem simultaneous (P : X → K × J → Bool) (h : K × T → J) (q : K × J → Bool)
    (hs : score P α univ h ≤ (Fintype.card (Test T J X):ℚ))
    (ha : Adequate K J T X α β δ)
    (l : List (T × J)) (hl : l.toFinset = univ) (hn : l.Nodup) :
    ∃ good : T × J → Bool, majority good l ∧
      ∀ p, good p = true → ∀ x, |(Fintype.card J:ℝ) * price P h q p x - hamming (P x) q| ≤
        δ * ((Fintype.card K:ℝ)*Fintype.card J) := by
  classical
  let d := (Fintype.card K:ℝ)*Fintype.card J
  let u := fun p x => errorVec h p (P x)
  have hg : Gram u d β := ⟨fun p x y => diagonal h p (P x) (P y),
    fun he hne x y => within he hne h (P x) (P y),
    fun he x y => cross_bound ha.tests P h hs he x y⟩
  have hd : 0 < d := by
    have := ha.rows
    have := Fintype.card_pos (α := J)
    unfold d
    positivity
  have hv : sqn (signs q) = d := by
    simp [sqn_eq,signs,d]
  let good := fun p => decide (reliable u (signs q) d δ p)
  have hh := hg.most hd ha.nonneg ha.slack ha.tol ha.batches _ hv
  refine ⟨good,?_,?_⟩
  · have hc : l.countP (fun p => !good p) =
        (univ.filter (fun p => ¬ reliable u (signs q) d δ p)).card := by
      rw [List.countP_eq_length_filter,← List.toFinset_card_of_nodup (hn.filter _),
        List.toFinset_filter,hl]
      simp [good]
    have hl' : l.length = Fintype.card (T × J) := by
      rw [← List.toFinset_card_of_nodup hn,hl,card_univ]
    have := count_neg good l
    unfold majority
    dsimp only at hh
    omega
  · intro p hp x
    have hr : reliable u (signs q) d δ p := of_decide_eq_true hp
    have hh := hr x
    unfold u at hh
    rw [dist_ip] at hh
    unfold price
    change _ ≤ δ*d
    have := mul_nonneg ha.tol hd.le
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hh).2],by linarith [(abs_le.mp hh).1]⟩

theorem combine_bound (P : X → K × J → Bool) (h : K × T → J) (q : K × J → Bool)
    (hs : score P α univ h ≤ (Fintype.card (Test T J X):ℚ))
    (ha : Adequate K J T X α β δ) (hc : 0 ≤ c)
    (l : List (T × J)) (hl : l.toFinset = univ) (hn : l.Nodup) (height : ℕ)
    (hh : l.length ≤ 2^height) (fallback : X) (candidate : T × J → X)
    (hchild : ∀ p x, (price P h q p (candidate p):ℝ) ≤ c * price P h q p x + η*Fintype.card K)
    (x : X) :
    (hamming (P (combine P h q fallback candidate l height)) q:ℝ) ≤
      c * hamming (P x) q + (η+(1+c+2*height)*δ)*((Fintype.card K:ℝ)*Fintype.card J) := by
  obtain ⟨good,hg,hp⟩ := simultaneous P h q hs ha l hl hn
  let d := (Fintype.card K:ℝ)*Fintype.card J
  have hnom (p) (hh : good p = true) :
      (hamming (P (candidate p)) q:ℝ) ≤ c*hamming (P x) q + (η+(1+c)*δ)*d := by
    have hl := (abs_le.mp (hp p hh (candidate p))).1
    have hu := mul_le_mul_of_nonneg_left (abs_le.mp (hp p hh x)).2 hc
    have hd := mul_le_mul_of_nonneg_left (hchild p x) (Nat.cast_nonneg (α := ℝ) (Fintype.card J))
    unfold d
    linarith
  have hh' := play_bound (value := fun a => (hamming (P a) q:ℝ)) fallback
    (Nat.cast_nonneg _) (mul_nonneg ha.tol (by positivity)) hp hnom height l hh hg
  unfold d at hh'
  exact hh'.trans_eq (by ring)

end
end DetANN.Blocks
