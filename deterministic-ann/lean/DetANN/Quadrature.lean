import DetANN.Local

/-!
For functions of interaction order d, evaluate a conditional average
without enumerating the Boolean cube. The three-way recursion is
executable over the rationals. A call on m signs has at most (2m+1)^d
leaves. The signs in the list can be visited in any order.
-/
open Finset
namespace DetANN

variable {I R : Type*} [DecidableEq I]

def pin (i : I) (b : Bool) (f : (I → Bool) → R) : (I → Bool) → R :=
  fun x => f (Function.update x i b)

def quad [Field R] : List I → ℕ → ((I → Bool) → R) → R
  | [], _, f => f (fun _ => false)
  | _::_, 0, f => f (fun _ => false)
  | i::l, d+1, f =>
    quad l (d+1) (pin i false f) +
      (quad l d (pin i true f) - quad l d (pin i false f)) / 2

def leaves : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _+1, 0 => 1
  | m+1, d+1 => leaves m (d+1) + 2 * leaves m d

theorem leaves_bound (m d : ℕ) : leaves m d ≤ (2*m+1)^d := by
  induction m generalizing d with
  | zero => simp [leaves]
  | succ m ih =>
    cases d with
    | zero => simp [leaves]
    | succ d =>
      rw [leaves]
      calc
        _ ≤ (2*m+1)^(d+1) + 2*(2*m+1)^d := by gcongr <;> apply ih
        _ = (2*m+1)^d*(2*(m+1)+1) := by ring
        _ ≤ _ := by rw [pow_succ _ d]; gcongr; omega

theorem quad_cast (l : List I) (d : ℕ) (f : (I → Bool) → ℚ) :
    (↑(quad l d f : ℚ) : ℝ) = quad l d (fun x => (f x:ℝ)) := by
  induction l generalizing d f with
  | nil => simp [quad]
  | cons i l ih =>
    have he (b : Bool) : pin i b (fun x => (f x:ℝ)) = fun x => (↑(pin i b f x : ℚ) : ℝ) := rfl
    cases d <;> simp only [quad, he, Rat.cast_add,Rat.cast_div,Rat.cast_sub,
      Rat.cast_ofNat,ih]

theorem quad_add [Field R] (l : List I) (d : ℕ) (f g : (I → Bool) → R) :
    quad l d (fun x => f x + g x) = quad l d f + quad l d g := by
  induction l generalizing d f g with
  | nil => simp [quad]
  | cons i l ih =>
    cases d with
    | zero => simp [quad]
    | succ d =>
      have he (b : Bool) : pin i b (fun x => f x + g x) =
          fun x => pin i b f x + pin i b g x := rfl
      simp only [quad, he, ih]
      ring

noncomputable section
variable [Fintype I] {d : ℕ} {S : Finset I} {f : (I → Bool) → ℝ}

theorem mean_pin (i : I) (f : (I → Bool) → ℝ) :
    mean f = (mean (pin i false f) + mean (pin i true f)) / 2 := by
  have he := conditional_step f ∅ (fun _ => false) i (notMem_empty _)
  rw [conditional_start] at he
  rw [← he]
  have h (b : Bool) :
      conditional f (insert i ∅) (Function.update (fun _ => false) i b) =
      mean (pin i b f) := by
    apply mean_congr
    intro x
    apply congrArg f
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [hj]
  simp only [h,mean,Fintype.sum_bool,Fintype.card_bool,Nat.cast_ofNat,add_comm]

omit [Fintype I] in
theorem Reads.pinned (hr : Reads S f) (i : I) (b : Bool) : Reads (S.erase i) (pin i b f) := by
  intro x y he
  apply hr
  intro j hj
  by_cases h : j = i
  · subst j; simp
  · simp [h,he j (mem_erase.mpr ⟨h,hj⟩)]

omit [Fintype I] in
theorem Reads.free (hr : Reads S f) (i : I) (hi : i ∉ S) (b : Bool) :
    pin i b f = f := by
  funext x
  apply hr
  intro j hj
  have h : j ≠ i := by rintro rfl; exact hi hj
  simp [h]

theorem Reads.constant (hr : Reads S f) (h : S = ∅) : f (fun _ => false) = mean f := by
  rw [← mean_const (Ω := I → Bool) (f (fun _ => false))]
  exact mean_congr fun x => hr _ _ (by simp [h])

theorem quad_local (l : List I) (hr : Reads S f) (hd : S.card ≤ d)
    (hl : ∀ i ∈ S, i ∈ l) : quad l d f = mean f := by
  induction l generalizing S d f with
  | nil =>
    rw [quad]
    exact hr.constant (eq_empty_of_forall_notMem fun i hi => List.not_mem_nil (hl i hi))
  | cons i l ih =>
    cases d with
    | zero =>
      rw [quad]
      exact hr.constant (card_eq_zero.mp (Nat.eq_zero_of_le_zero hd))
    | succ d =>
      have hsub : ∀ j ∈ S.erase i, j ∈ l := by
        intro j hj
        obtain ⟨hne,hmem⟩ := mem_erase.mp hj
        exact (List.mem_cons.mp (hl j hmem)).resolve_left hne
      rw [quad]
      by_cases hi : i ∈ S
      · have hk : (S.erase i).card ≤ d := by rw [card_erase_of_mem hi]; omega
        rw [ih (hr.pinned i false) (by omega : (S.erase i).card ≤ d+1) hsub,
          ih (hr.pinned i true) hk hsub, ih (hr.pinned i false) hk hsub,mean_pin i f]
        ring
      · rw [hr.free i hi true, hr.free i hi false, sub_self, zero_div,add_zero]
        rw [erase_eq_of_notMem hi] at hsub
        exact ih hr hd hsub

theorem Local.quad_eq (hf : Local d f) (l : List I) (hl : ∀ i, i ∈ l) :
    quad l d f = mean f := by
  induction hf with
  | part hu hr => exact quad_local l hr hu (fun i _ => hl i)
  | add _ _ h₁ h₂ => rw [quad_add,h₁,h₂,mean_add]

theorem Local.conditional_eq (hf : Local d f) (l : List I) (hl : ∀ i, i ∈ l)
    (s : Finset I) (x : I → Bool) :
    conditional f s x = quad l d (fun y => f fun i => if i ∈ s then x i else y i) :=
  ((hf.fix s x).quad_eq l hl).symm

end
end DetANN
