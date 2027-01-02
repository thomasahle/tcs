import DetANN.ViewTree

/-!
The mesh leaves at least 1/t² of slack in the approximation factor.
It can pay for additive errors from dimension reduction. The algorithm
and its chosen thresholds do not change.
-/
open Real Filter Topology DetANN.Sizes DetANN.Rational
namespace DetANN.Blocks

variable {n t D p : ℕ} {a γ c u q η : ℝ}

noncomputable def reduced (c : ℝ) (t : ℕ) := c - 1/(t:ℝ)^2

theorem reduced_le (c : ℝ) (t : ℕ) : reduced c t ≤ c := sub_le_self _ (by positivity)

theorem angular_margin (ht : 3 ≤ t) (h : 1 < reduced c t) (ha : a = 1-1/c) :
    cutoff a t + 5 * tol t ≤ 1 - 1/reduced c t - sigma t/reduced c t := by
  have hc := h.trans_le (reduced_le c t)
  have hc' : 0 < c := by linarith
  have hr : 0 < reduced c t := by linarith
  have h₁ : 1/reduced c t - 1/c ≤ 1/(t:ℝ)^2 := by
    rw [div_sub_div _ _ hr.ne' hc'.ne', one_mul,mul_one]
    have he : c - reduced c t = 1/(t:ℝ)^2 := by unfold reduced; ring
    rw [he]
    exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le h.le hc.le)
  have h₂ : sigma t / reduced c t ≤ sigma t :=
    div_le_self (by unfold sigma; positivity) h.le
  have h₃ : 5*tol t ≤ 1/(t:ℝ)^2 := by
    have hh : (3:ℝ) ≤ t := by exact_mod_cast ht
    have hp : (0:ℝ) < t := by linarith
    unfold tol
    field_simp
    nlinarith
  have h₄ := rounded_le (angle_range hc ha).1.le t
  unfold cutoff
  unfold sigma at h₂ ⊢
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ ha ⊢
  linarith

theorem improve (ht : 3 ≤ t) (hc : 1 < reduced c t) (ha : a = 1-1/c)
    (hs : (parameters a γ t).TreeParams D 1 (Sizes.slots t) (h t) (sigma t) c) :
    (parameters a γ t).TreeParams D 1 (Sizes.slots t) (h t) (sigma t) (reduced c t) :=
  { hs with reps := { hs.reps with approx := hc, slack := angular_margin ht hc ha } }

theorem reduced_correct (P : Words n D) (hn : 0 < n) (ht : 3 ≤ scale n)
    (hc : 1 < reduced c (scale n)) (ha : a = 1-1/c) (γ : ℝ) :
    Correct (assemble (mesh a (scale n)) (mesh γ (scale n)) P) P (reduced c (scale n)) := by
  by_cases hg : ready (mesh a (scale n)) (mesh γ (scale n)) (scale n) D = true
  · obtain ⟨hl,hd,hs⟩ := guarded (hc.trans_le (reduced_le _ _)) ha hg
    obtain ⟨T,hT,he⟩ := assemble_params P hn hl hd (improve ht hc ha hs) hg
    have ht' : 0 < scale n := by omega
    have hb : 0 < (parameters a γ (scale n)).b := by change 0 < scale n^32; positivity
    rw [← he]
    intro y
    obtain ⟨i,_,h,hc'⟩ := hT.nearest y
    exact ⟨i,(T.pack_answer hb P y).trans h,hc'⟩
  · rw [assemble,if_neg hg]
    exact scan_correct P hn hc

def power (t : ℕ) := t/192

structure Base (n p : ℕ) (c : ℝ) : Prop where
  pop : 0 < n
  max : n ≤ 2^size p
  level : 0 < p
  scale_ok : 3 ≤ Sizes.scale n
  valid : 1 < reduced c (Sizes.scale n)
  bounded : c ≤ size p

theorem Base.exists_leaves (h : Base n p c) (ha : a = 1-1/c) (γ : ℝ) :
    ∃ A B : ℝ, Leaves n p (mesh a (scale n)) (mesh γ (scale n)) (reduced c (scale n)) A B := by
  classical
  let All := (j : Fin (192*p+1)) × Words n (2^j.val) × (Fin (2^j.val) → Bool)
  let W (v : All) :=
    let I := assemble (mesh a (scale n)) (mesh γ (scale n)) v.2.1
    n*(2^v.1.val+1)+I.tree.cells+I.tree.ticks v.2.2
  let L := Finset.univ.sup W
  have hb (v : All) : W v ≤ L := Finset.le_sup (f := W) (Finset.mem_univ v)
  refine ⟨(n:ℝ)+L,1+(L:ℝ),h.pop,h.max,h.level,by linarith [h.valid],
    (reduced_le _ _).trans h.bounded,le_add_of_nonneg_right (by positivity),
    le_add_of_nonneg_right (by positivity),?_⟩
  intro s hs P
  refine ⟨reduced_correct P h.pop h.scale_ok h.valid ha γ,?_,?_⟩
  · have hl := hb ⟨⟨s,by omega⟩,P,fun _ => false⟩
    exact le_trans (Nat.cast_le.mpr ((Nat.le_add_right _ _).trans hl))
      (le_add_of_nonneg_left (Nat.cast_nonneg n))
  · intro y
    have hl := hb ⟨⟨s,by omega⟩,P,y⟩
    exact le_trans (Nat.cast_le.mpr ((Nat.le_add_left _ _).trans hl))
      (le_add_of_nonneg_left zero_le_one)

end DetANN.Blocks
