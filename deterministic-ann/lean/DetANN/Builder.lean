import DetANN.RationalSize
import DetANN.Index

/-!
Preprocessing on Boolean data given the finite scalar parameters.
This is the polynomial-preprocessing version. It counts neighbours
directly and evaluates the data penalty on ordered pairs. The
recursion argument below is the sum of the two remaining budgets.
-/
open Finset
namespace DetANN.Rational

variable {n D B l : ℕ} {σ c : ℝ} {τ : ℚ} {s : Scale} {z : Tests}

abbrev Output (r : Recipe) (n D : ℕ) := Lookup.Packed D r.b r.M r.T (Fin n)

def stop (r : Recipe) (N : Region n D) : Output r n D :=
  if h : N.S.Nonempty then .leaf (N.S.min' h) else .empty

def construct (r : Recipe) (P : Words n D) : ℕ → Region n D → Output r n D
  | 0, N => stop r N
  | fuel+1, N =>
    if N.S.Nonempty ∧ 1/4 ≤ N.R then
      let g := residual P N.p r.τ r.B N.S
      let out := sizes r P N g.1
      .node (out.checks.sort (· ≤ ·)) out.g
        (((Lookup.pairs r.B (distCount (Fintype.card (Fin D)) 1)).map fun i =>
          (Lookup.Label.radius,construct r P fuel (radial P r.τ N g.2 i))) ++
        ((Lookup.choices r.M r.T).map fun i =>
          (Lookup.Label.size i,construct r P fuel ⟨out.sets i,N.p,N.R⟩)))
    else stop r N

def root (n D : ℕ) : Region n D := ⟨univ,fun _ => 1/2,(D:ℚ)/4⟩

def preprocess (r : Recipe) (fuel : ℕ) (P : Words n D) := construct r P fuel (root n D)

noncomputable section

def Produced (s : Scale) (B l F C : ℕ) (c : ℝ) (P : Words n D) (S : Population n)
    (out : Lookup.Packed D s.b s.maps s.draws (Fin n)) :=
  ∃ t : s.Tree B 1 (Fin D) (Fin n), t.Handles (points P) S c l F C ∧ t.pack = out

theorem construct_empty (P : Words n D) (N : Region n D) (h : ¬N.S.Nonempty)
    (F C fuel : ℕ) :
    Produced s B l F C c P N.S (construct (recipe s B l τ z) P fuel N) := by
  refine ⟨.empty,?_,?_⟩
  · rw [not_nonempty_iff_eq_empty.mp h]
    exact Scale.Tree.handles_empty _ _ _ _ _
  · cases fuel <;> simp only [construct,stop,Scale.Tree.pack,dif_neg h,
      if_neg (show ¬ (N.S.Nonempty ∧ 1/4 ≤ N.R) from fun he => h he.1)] <;> rfl

theorem construct_small (P : Words n D) (N : Region n D)
    (hs : s.TreeParams (Fintype.card (Fin D)) 1 B l σ c) (hn : N.S.Nonempty)
    (hx : OnSphere (points P) N.S (lift N.p) N.R) (hr : (N.R:ℝ) < 1/4) (F C fuel : ℕ) :
    Produced s B l F C c P N.S (construct (recipe s B l τ z) P fuel N) := by
  have hh : N.R < 1/4 := by rw [← Rat.cast_lt (K := ℝ)]; push_cast; exact hr
  have ha := min'_mem N.S hn
  refine ⟨.leaf _,Scale.Tree.handles_leaf _ _ _ _ hs.reps.approx.le ha ?_,?_⟩
  · exact fun a h => small_sphere hx (fun i => boolean_grid (P i)) hr a h _ ha
  · cases fuel <;> simp only [construct,stop,Scale.Tree.pack,dif_pos hn,
      if_neg (show ¬ (N.S.Nonempty ∧ 1/4 ≤ N.R) from fun he => hh.not_ge he.2)] <;> rfl

theorem construct_spec (P : Words n D)
    (hz : Fits z s) (ht : (τ:ℝ) = s.τ) (hs : s.TreeParams (Fintype.card (Fin D)) 1 B l σ c)
    (N : Region n D) (hx : OnSphere (points P) N.S (lift N.p) N.R)
    (F C fuel : ℕ) (hF : (N.S.card:ℝ)*s.shrink^F < 1)
    (hC : (N.R:ℝ) * radiusRatio s.τ ^ C < 1/4) (hf : F+C ≤ fuel) :
    Produced s B l F C c P N.S (construct (recipe s B l τ z) P fuel N) := by
  induction F generalizing N C fuel with
  | zero =>
    have he : N.S = ∅ := by
      simpa only [pow_zero,mul_one,Nat.cast_lt_one,card_eq_zero] using hF
    exact construct_empty P N (by simp [he]) _ _ _
  | succ F ihF =>
    induction C generalizing N fuel with
    | zero =>
      by_cases hn : N.S.Nonempty
      · exact construct_small P N hs hn hx (by simpa using hC) _ _ _
      · exact construct_empty P N hn _ _ _
    | succ C ihC =>
      by_cases hn : N.S.Nonempty
      case neg => exact construct_empty P N hn _ _ _
      by_cases hsmall : (N.R:ℝ) < 1/4
      · exact construct_small P N hs hn hx hsmall _ _ _
      have hR : 0 < (N.R:ℝ) := by linarith
      have hgo : 1/4 ≤ N.R := by rw [← Rat.cast_le (K := ℝ)]; push_cast; exact le_of_not_gt hsmall
      cases fuel with
      | zero => omega
      | succ fuel =>
        let r := recipe s B l τ z
        let g := residual P N.p τ B N.S
        let ray (i : Radius B D) := radial P τ N g.2 i
        let out := sizes r P N g.1
        let bin (i : Option s.Index) : Region n D := ⟨out.sets i,N.p,N.R⟩
        obtain ⟨pivots,hsub,hG,hcov,hgs,hdeg⟩ :=
          radial_spec P N hs.reps.nonneg ht hs.slots_pos hn
        obtain ⟨rule,hgate,plan,hl⟩ := size_spec P N g.1 hz ht hs hx hR hsub hdeg
        have hr (i : Radius B D) : Produced s B l (F+1) C c P (ray i).S
            (construct r P fuel (ray i)) := by
          by_cases hi : (ray i).S.Nonempty
          case neg => exact construct_empty P (ray i) hi _ _ _
          obtain ⟨hx',hdec⟩ := radial_small P N hG hs.reps.nonneg ht hx hR i hi
          apply ihC _ hx' fuel _ _ (by omega)
          · have hh : ((ray i).S.card:ℝ) ≤ N.S.card := by exact_mod_cast card_le_card (hgs i)
            exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hh
              (pow_nonneg hs.level.cap.shrink.le _)) hF
          · have hpos := radiusRatio_pos hs.reps.nonneg hs.tol
            apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hdec (pow_nonneg hpos.le C))
            rw [mul_assoc, ← pow_succ']
            exact hC
        have hd (i : Option s.Index) : Produced s B l F (C+1) c P (bin i).S
            (construct r P fuel (bin i)) := by
          have hxs : OnSphere (points P) (bin i).S (lift (bin i).p) (bin i).R :=
            fun a ha => hx a (hsub (hl.sub _ ha))
          apply ihF _ hxs _ _ _ hC (by omega)
          have hh := mul_le_mul_of_nonneg_right (hl.size i) (pow_nonneg hs.level.cap.shrink.le F)
          apply lt_of_le_of_lt hh
          rw [mul_comm s.shrink,mul_assoc,← pow_succ']
          exact hF
        unfold Produced at hr hd
        choose rad hrad erad using hr
        choose sub hsz esub using hd
        refine ⟨.node out.checks rule rad sub,
          Scale.Tree.handles_node hx hR pivots plan hn hsub hcov hgs hl hrad hsz,?_⟩
        rw [Scale.Tree.pack,construct,if_pos ⟨hn,hgo⟩]
        simp only [erad,esub,hgate]
        rfl

/-- For every data set, the procedure returns exactly the compiled
version of a certified search tree. The choices in this implementation
are independent of any query and its promised radius. -/
theorem preprocess_spec (P : Words n D) (hn : 0 < n) (hz : Fits z s) (ht : (τ:ℝ) = s.τ)
    (hs : s.TreeParams D 1 B l σ c) (F C fuel : ℕ)
    (hF : (n:ℝ)*s.shrink^F < 1)
    (hC : (D:ℝ)*radiusRatio s.τ ^ C < 1) (hf : F+C ≤ fuel) :
    ∃ t : s.Tree B 1 (Fin D) (Fin n),
      Scale.HammingIndex P c l F C t ∧ t.pack = preprocess (recipe s B l τ z) fuel P := by
  have hh : s.TreeParams (Fintype.card (Fin D)) 1 B l σ c := by simpa
  have he : lift (root n D).p = fun _ => 1/2 := by funext i; simp [root,lift]
  have hr : ((root n D).R:ℝ) = D/4 := by simp [root]
  have hx : OnSphere (points P) (root n D).S (lift (root n D).p) (root n D).R := by
    rw [he,hr]
    intro i _
    simpa [points] using boolean_sphere (P i)
  obtain ⟨t,hT,hp⟩ := construct_spec P hz ht hh (root n D) hx F C fuel (by simpa [root] using hF)
    (by rw [hr]; linarith) hf
  exact ⟨t,Scale.hamming_of_handles P hn hT,hp⟩

end
end DetANN.Rational
