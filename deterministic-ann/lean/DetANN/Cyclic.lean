import DetANN.ProductTest
import DetANN.RationalProjection

/-!
Partition K × J into |J| equal blocks by a cyclic shift in each row.
Each batch has its own shifts. A product test for two different batches
is exposed one shift at a time. An unknown shift gives mean zero.
-/
open Finset
namespace DetANN.Blocks

abbrev Test (T J X : Type*) := Bool × (T × J) × (T × J) × X × X

variable {K J T X : Type*}
variable [AddCommGroup J] [Fintype J] [DecidableEq J] [DecidableEq T] [DecidableEq K]

def weight (j u a : J) : ℚ := (if j+u = a then (Fintype.card J:ℚ) else 0) - 1

theorem weight_avg (j a : J) : mean (fun u => (weight j u a:ℝ)) = 0 := by
  have he (u : J) : j + u = a ↔ u = -j + a := by
    constructor
    · intro h
      rw [← h,← add_assoc,neg_add_cancel,zero_add]
    · rintro rfl
      rw [← add_assoc,add_neg_cancel,zero_add]
  simp [weight,mean,he,sum_sub_distrib,apply_ite Rat.cast]

def exposed (s : Finset (K × T)) (h : K × T → J) (p : T × J) (k : K) (a : J) : ℚ :=
  if (k,p.1) ∈ s then weight p.2 (h (k,p.1)) a else 0

def piece (s : Finset (K × T)) (h : K × T → J) (p q : T × J) (k : K) (a : J) : ℚ :=
  exposed s h p k a * exposed s h q k a

def term (P : X → K × J → Bool) (s : Finset (K × T)) (h : K × T → J)
    (test : Test T J X) (k : K) : ℚ :=
  let (sg,p,q,x,y) := test
  if p.1 = q.1 then 0 else
    ∑ a : J, (Rational.sign sg * Rational.sign (P x (k,a)) * Rational.sign (P y (k,a))) *
      piece s h p q k a

variable {s : Finset (K × T)} {i : K × T} {k : K} {p q : T × J}

theorem unchanged (h : K × T → J) (a u : J) (hi : (k,p.1) ≠ i) :
    exposed (insert i s) (Function.update h i u) p k a = exposed s h p k a := by
  simp [exposed,hi]

theorem piece_step (h : K × T → J) (a : J) (hi : i ∉ s) (hp : p.1 ≠ q.1) :
    mean (fun u => (piece (insert i s) (Function.update h i u) p q k a:ℝ)) =
      (piece s h p q k a:ℝ) := by
  by_cases hk : (k,p.1) = i
  · subst i
    have hh : (k,q.1) ≠ (k,p.1) := by simp [hp.symm]
    simp only [piece,unchanged h a _ hh, Rat.cast_mul,mean_mul_const]
    simp [exposed,hi,weight_avg]
  by_cases hl : (k,q.1) = i
  · subst i
    simp only [piece,unchanged h a _ hk,Rat.cast_mul,mean_scale]
    simp [exposed,hi,weight_avg]
  simp only [piece,unchanged h a _ hk,unchanged h a _ hl,mean_const]

theorem term_same (P : X → K × J → Bool) (h : K × T → J)
    (test : Test T J X) (u : J) (hk : k ≠ i.1) :
    term P (insert i s) (Function.update h i u) test k = term P s h test k := by
  rcases i with ⟨l,t⟩
  change k ≠ l at hk
  rcases test with ⟨sg,p,q,x,y⟩
  have hh (r : T × J) : (k,r.1) ≠ (l,t) := by simp [hk]
  simp only [term,piece,unchanged h _ u (hh p),unchanged h _ u (hh q)]

theorem term_step (P : X → K × J → Bool) (h : K × T → J)
    (test : Test T J X) (hi : i ∉ s) :
    mean (fun u => (term P (insert i s) (Function.update h i u) test k:ℝ)) =
      (term P s h test k:ℝ) := by
  rcases test with ⟨sg,p,q,x,y⟩
  by_cases he : p.1 = q.1
  · simp [term,he]
  simp only [term,if_neg he,Rat.cast_sum,Rat.cast_mul,mean_sum,mean_scale,piece_step h _ hi he]

variable [Fintype K]

def charge (P : X → K × J → Bool) (α : ℚ) (s : Finset (K × T)) (h : K × T → J)
    (test : Test T J X) : ℚ := ∏ k, (1+α*term P s h test k)

theorem charge_step (P : X → K × J → Bool) (α : ℚ) (h : K × T → J)
    (test : Test T J X) (hi : i ∉ s) :
    mean (fun u => (charge P α (insert i s) (Function.update h i u) test:ℝ)) =
      (charge P α s h test:ℝ) := by
  simp only [charge,Rat.cast_prod,Rat.cast_add,Rat.cast_one,Rat.cast_mul]
  apply mean_change_one i.1
  · simp only [mean_add,mean_const,mean_scale,term_step P h test hi]
  · intro u k hk
    rw [term_same P h test u hk]

variable [Fintype T] [Fintype X]

def score (P : X → K × J → Bool) (α : ℚ) (s : Finset (K × T)) (h : K × T → J) : ℚ :=
  ∑ t : Test T J X, charge P α s h t

def shifts (P : X → K × J → Bool) (α : ℚ) (colors : List J) (order : List (K × T)) :=
  chooseAll 0 colors (score P α) order

theorem score_bound (P : X → K × J → Bool) (α : ℚ) {colors : List J} (hc : ∀ j, j ∈ colors)
    {order : List (K × T)} (ho : ∀ i, i ∈ order) :
    score P α univ (shifts P α colors order) ≤ (Fintype.card (Test T J X):ℚ) := by
  have hs : ∀ (s : Finset (K × T)) h i, i ∉ s →
      mean (fun u => (score P α (insert i s) (Function.update h i u):ℝ)) ≤
        (score P α s h:ℝ) := by
    intro s h i hi
    simp only [score,Rat.cast_sum,mean_sum,charge_step P α h _ hi,le_refl]
  have hb := chooseAll_bound 0 colors hc (score P α) hs order
  rw [show order.toFinset = univ by ext; simp [ho]] at hb
  have he (test : Test T J X) : charge P α ∅ (fun _ : K × T => 0) test = 1 := by
    rcases test with ⟨sg,p,q,x,y⟩
    simp [charge,term,piece,exposed]
  refine hb.trans ?_
  simp [score,he]

end DetANN.Blocks
