import DetANN.Join

/-!
Existence and resource accounting of the complete finite search tree.
F and C count the two types of step separately. A radius step preserves
the size budget, and a size step preserves the radius budget.
-/
noncomputable section
open Real Finset
open scoped Classical
namespace DetANN.Scale

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] {s : Scale}
    {B U l : ℕ} {σ c : ℝ}

theorem sphere_tree (P : X → Vec ι)
    (hs : s.TreeParams (Fintype.card ι) U B l σ c) (hg : ∀ i, OnGrid U (P i))
    (S : Finset X) (p : Vec ι) (R : ℝ) (hx : OnSphere P S p R)
    (F C : ℕ) (hF : (S.card:ℝ)*s.shrink^F < 1)
    (hC : R * radiusRatio s.τ ^ C < 1/4) :
    ∃ t : s.Tree B U ι X, t.Handles P S c l F C := by
  induction F generalizing S p R C with
  | zero =>
    have hz : S = ∅ := by
      simpa only [pow_zero, mul_one, Nat.cast_lt_one, card_eq_zero] using hF
    rw [hz]
    exact ⟨.empty, Tree.handles_empty _ _ _ _ _⟩
  | succ F ihF =>
    induction C generalizing S p R with
    | zero =>
      by_cases hn : S.Nonempty
      · obtain ⟨a,ha⟩ := hn
        have hR : R < 1/4 := by simpa using hC
        exact ⟨.leaf a, Tree.handles_leaf P _ _ _ hs.reps.approx.le ha
          (fun b hb => small_sphere hx hg hR b hb a ha)⟩
      · rw [not_nonempty_iff_eq_empty.mp hn]
        exact ⟨.empty, Tree.handles_empty _ _ _ _ _⟩
    | succ C ihC =>
      by_cases hn : S.Nonempty
      case neg =>
        rw [not_nonempty_iff_eq_empty.mp hn]
        exact ⟨.empty, Tree.handles_empty _ _ _ _ _⟩
      by_cases hsmall : R < 1/4
      · obtain ⟨a,ha⟩ := hn
        exact ⟨.leaf a, Tree.handles_leaf P _ _ _ hs.reps.approx.le ha
          (fun b hb => small_sphere hx hg hsmall b hb a ha)⟩
      have hR : 0 < R := by linarith
      obtain ⟨T,G,pivots,hsub,hcov,hgsub,hsmall',hdeg⟩ :=
        radius_children hx hR hn hg hs.slots_pos hs.reps.nonneg
      obtain ⟨tests,rule,L,plan,hl⟩ := s.size_split P p hs hg hx hR hsub hdeg
      have hr (i : RadiusSlot B (Fintype.card ι) U) :
          ∃ t : s.Tree B U ι X, t.Handles P (G i) c l (F+1) C := by
        by_cases hi : (G i).Nonempty
        case neg =>
          rw [not_nonempty_iff_eq_empty.mp hi]
          exact ⟨.empty, Tree.handles_empty _ _ _ _ _⟩
        obtain ⟨p',R',h',hdec⟩ := hsmall' _ hi
        apply ihC _ p' R' h'
        · have hh : ((G i).card:ℝ) ≤ S.card := by exact_mod_cast card_le_card (hgsub i)
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hh
            (pow_nonneg hs.level.cap.shrink.le _)) hF
        · have ht := radiusRatio_pos hs.reps.nonneg hs.tol
          apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hdec (pow_nonneg ht.le C))
          rw [mul_assoc, ← pow_succ']
          exact hC
      have hd (i : Option s.Index) :
          ∃ t : s.Tree B U ι X, t.Handles P (L i) c l F (C+1) := by
        have hxs : OnSphere P (L i) p R := fun a ha => hx a (hsub (hl.sub _ ha))
        apply ihF _ p R hxs _ _ hC
        have hb := mul_le_mul_of_nonneg_right (hl.size i) (pow_nonneg hs.level.cap.shrink.le F)
        apply lt_of_le_of_lt hb
        rw [mul_comm s.shrink, mul_assoc, ← pow_succ']
        exact hF
      choose rad hrad using hr
      choose sub hsz using hd
      exact ⟨.node tests rule rad sub, Tree.handles_node hx hR pivots plan hn hsub hcov hgsub hl hrad hsz⟩

end DetANN.Scale
