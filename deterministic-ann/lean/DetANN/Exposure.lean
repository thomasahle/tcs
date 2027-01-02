import DetANN.Parity

/-!
Expose one bucket label at a time. With no distinguished coordinate
we average parity signs over buckets. With a distinguished coordinate
we read the negative parity sign of its bucket, omitting that coordinate
from the parity. The partial expectations factor over coordinates.
-/
open Finset
namespace DetANN.Parity

variable {T I B X : Type*} [DecidableEq T] [DecidableEq I] [DecidableEq B]
variable [Fintype I] [Fintype B] [Nonempty B]

abbrev Test (X I : Type*) := X × X × Option I

def factor (x y : I → Bool) (a : Option I) (b : B) (i : I) (u : B) : ℚ :=
  if a = some i then (if u = b then 1 else 0)
  else if u = b then negBit (x i)*negBit (y i) else 1

def average (f : B → ℚ) : ℚ := (∑ u, f u) / Fintype.card B

def partialFactor (s : Finset (T × I)) (h : T × I → B) (t : T)
    (i : I) (f : B → ℚ) := if (t,i) ∈ s then f (h (t,i)) else average f

def weight (B : Type*) [Fintype B] (a : Option I) : ℚ :=
  match a with
  | none => 1/(Fintype.card B:ℚ)
  | some _ => -1

def stat (x y : I → Bool) (a : Option I) (s : Finset (T × I)) (h : T × I → B) (t : T) : ℚ :=
  weight B a * ∑ b, ∏ i, partialFactor s h t i (factor x y a b i)

def shift (P : X → I → Bool) (s : Finset (T × I)) (h : T × I → B) (v : Test X I) (t : T) :=
  let (x,y,a) := v
  stat (P x) (P y) a s h t - stat (P x) (P y) a ∅ h t

variable {s : Finset (T × I)} {j : T × I}

omit [Nonempty B] [DecidableEq B] in
theorem average_cast (f : B → ℚ) : (average f:ℝ) = mean fun z => (f z:ℝ) := by
  simp [average,mean]

omit [Fintype I] [Nonempty B] [DecidableEq B] in
theorem unchanged (h : T × I → B) (u : B) {t : T} {i : I}
    (hne : (t,i) ≠ j) (f : B → ℚ) :
    partialFactor (insert j s) (Function.update h j u) t i f = partialFactor s h t i f := by
  simp [partialFactor,hne]

omit [Fintype I] [Nonempty B] [DecidableEq B] in
theorem at_step (h : T × I → B) (hj : j ∉ s) (f : B → ℚ) :
    mean (fun u => (partialFactor (insert j s) (Function.update h j u) j.1 j.2 f:ℝ)) =
      (partialFactor s h j.1 j.2 f:ℝ) := by
  simp [partialFactor,hj,average_cast]

omit [Nonempty B] in
theorem stat_step (x y : I → Bool) (a : Option I) (h : T × I → B) (hj : j ∉ s) :
    mean (fun u => (stat x y a (insert j s) (Function.update h j u) j.1:ℝ)) =
      (stat x y a s h j.1:ℝ) := by
  simp only [stat,Rat.cast_mul,Rat.cast_sum,Rat.cast_prod,mean_scale,mean_sum]
  apply congrArg (_ * ·)
  apply sum_congr rfl
  intro b _
  apply mean_change_one j.2
  · exact at_step h hj _
  · intro u i hi
    rw [unchanged h u (fun he => hi (congrArg Prod.snd he))]

omit [Nonempty B] in
theorem empty_same (x y : I → Bool) (a : Option I) (t : T) (h h' : T × I → B) :
    stat x y a ∅ h t = stat x y a ∅ h' t := by simp [stat,partialFactor]

omit [Nonempty B] in
theorem shift_other (P : X → I → Bool) (h : T × I → B) (v : Test X I)
    (u : B) {t : T} (ht : t ≠ j.1) :
    shift P (insert j s) (Function.update h j u) v t = shift P s h v t := by
  obtain ⟨x,y,a⟩ := v
  simp only [shift,empty_same _ _ _ _ (Function.update h j u) h]
  unfold stat
  have hne (i : I) : (t,i) ≠ j := fun he => ht (congrArg Prod.fst he)
  simp only [unchanged h u (hne _)]

theorem shift_step (P : X → I → Bool) (h : T × I → B) (v : Test X I) (hj : j ∉ s) :
    mean (fun u => (shift P (insert j s) (Function.update h j u) v j.1:ℝ)) =
      (shift P s h v j.1:ℝ) := by
  obtain ⟨x,y,a⟩ := v
  simp only [shift,empty_same _ _ _ _ (Function.update h j _) h,
    Rat.cast_sub,mean_sub,mean_const,stat_step _ _ _ _ hj]

variable [Fintype T] [Fintype X]

def score (P : X → I → Bool) (α : ℚ) (s : Finset (T × I)) (h : T × I → B) : ℚ :=
  ∑ v : Test X I, ∏ t, (1+α*shift P s h v t)

def labels (P : X → I → Bool) (α : ℚ) (z : B) (opts : List B) (l : List (T × I)) :=
  chooseAll z opts (score P α) l

theorem score_bound (P : X → I → Bool) (α : ℚ) (z : B) {opts : List B} (ho : ∀ i, i ∈ opts)
    {l : List (T × I)} (hl : ∀ j, j ∈ l) :
    score P α univ (labels P α z opts l) ≤ (Fintype.card (Test X I):ℚ) := by
  have hs : ∀ (s : Finset (T × I)) (h : T × I → B) j, j ∉ s →
      mean (fun u => (score P α (insert j s) (Function.update h j u):ℝ)) ≤
        (score P α s h:ℝ) := by
    intro s h j hj
    apply le_of_eq
    simp only [score,Rat.cast_sum,Rat.cast_prod,Rat.cast_add,Rat.cast_one,Rat.cast_mul,mean_sum]
    apply sum_congr rfl
    intro v _
    apply mean_change_one j.1
    · simp only [mean_add,mean_const,mean_scale,shift_step P h v hj]
    · intro u t ht
      rw [shift_other P h v u ht]
  have h := chooseAll_bound z opts ho (score P α) hs l
  rw [eq_univ_of_forall (fun i => List.mem_toFinset.mpr (hl i))] at h
  exact h.trans (by simp [score,shift])

end DetANN.Parity
