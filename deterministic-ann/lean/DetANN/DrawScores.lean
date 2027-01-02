import DetANN.Selection

/-!
The cover objective also has a small exact conditional evaluator.
The product in each summand is over slots. The only sample space
that the evaluator enumerates is one tape, never a sequence of tapes.
-/
open Finset
namespace DetANN

variable {V Ω T : Type*} [Fintype V] [Fintype Ω] [Fintype T] [DecidableEq T]

def flag (b : Bool) : ℚ := if b then 1 else 0
def averageQ (f : Ω → ℚ) : ℚ := (∑ x, f x) / Fintype.card Ω

def drawRate (s : Finset T) (x : T → Ω) (P : Ω → Bool) (i : T) : ℚ :=
  if i ∈ s then flag (P (x i)) else averageQ (fun y => flag (P y))

def noHit (s : Finset T) (x : T → Ω) (P : Ω → Bool) : ℚ :=
  ∏ i, (1 - drawRate s x P i)

def usage (s : Finset T) (x : T → Ω) (P : Ω → Bool) (k : ℕ) : ℚ :=
  (∏ i, (1 + drawRate s x P i)) / (2:ℚ)^k

def drawScore (A B : V → Ω → Bool) (R : V → V → Bool) (k l : ℕ)
    (s : Finset T) (x : T → Ω) : ℚ :=
  (∑ i, ∑ j, flag (R i j) * noHit s x (fun y => A i y && B j y)) +
    (∑ i, usage s x (A i) k) + ∑ j, usage s x (B j) l

theorem flag_cast (b : Bool) : (flag b:ℝ) = mark (b = true) := by
  cases b <;> simp [flag,mark]

theorem averageQ_cast (f : Ω → ℚ) :
    (averageQ f:ℝ) = mean (fun y => (f y:ℝ)) := by
  simp [averageQ,mean]

variable [Nonempty Ω]

omit [Fintype T] in
theorem drawRate_cast (s : Finset T) (x : T → Ω)
    {P : Ω → Bool} {Q : Ω → Prop} (h : ∀ y, P y = true ↔ Q y) (i : T) :
    (drawRate s x P i:ℝ) = mean (fun y => mark (Q (if i ∈ s then x i else y))) := by
  by_cases hi : i ∈ s <;> simp [drawRate,hi,averageQ_cast,flag_cast,h]

theorem noHit_cast (s : Finset T) (x : T → Ω)
    {P : Ω → Bool} {Q : Ω → Prop} (h : ∀ y, P y = true ↔ Q y) :
    (noHit s x P:ℝ) = conditional (fun a => mark (missed Q a)) s x := by
  unfold noHit conditional missed
  simp only [Rat.cast_prod,Rat.cast_sub,Rat.cast_one,drawRate_cast s x h,
    mark_forall,mark_not]
  rw [mean_pi_prod (f := fun i y => 1-mark (Q (if i ∈ s then x i else y)))]
  simp only [mean_sub,mean_const]

theorem usage_cast (s : Finset T) (x : T → Ω)
    {P : Ω → Bool} {Q : Ω → Prop} (h : ∀ y, P y = true ↔ Q y) (k : ℕ) :
    (usage s x P k:ℝ) = conditional (charge Q k) s x := by
  unfold usage conditional charge
  simp only [Rat.cast_div,Rat.cast_prod,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_add,
    Rat.cast_one,drawRate_cast s x h,charge_prod]
  simp only [div_eq_mul_inv, mean_mul_const]
  rw [mean_pi_prod (f := fun i y => 1+mark (Q (if i ∈ s then x i else y)))]
  simp only [mean_add,mean_const]

theorem drawScore_cast {A B : V → Ω → Bool} {R : V → V → Bool}
    {U Q : V → Ω → Prop} {C : V → V → Prop}
    (hu : ∀ i y, A i y = true ↔ U i y) (hq : ∀ j y, B j y = true ↔ Q j y)
    (hc : ∀ i j, R i j = true ↔ C i j) (k l : ℕ) (s : Finset T) (x : T → Ω) :
    (drawScore A B R k l s x:ℝ) = conditional (objective U Q C k l) s x := by
  have hn (i j : V) :
      (noHit s x (fun y => A i y && B j y):ℝ) =
      conditional (fun a => mark (missed (fun y => U i y ∧ Q j y) a)) s x :=
    noHit_cast s x (fun y => by simp [hu,hq])
  have ha (i : V) := usage_cast s x (hu i) k
  have hb (j : V) := usage_cast s x (hq j) l
  unfold drawScore objective
  simp only [Rat.cast_add,Rat.cast_sum,Rat.cast_mul,flag_cast,hc,hn,ha,hb,
    conditional,mark_and,mean_add,mean_sum,mean_scale]

end DetANN
