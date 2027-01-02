import DetANN.RationalSphere

/-!
The parameters used in the executable procedure are all natural
numbers and rationals. A size split either sends the small residual
to one slot, or builds the complete rational filter family and
materializes its gate and data lists.
-/
open Finset
namespace DetANN.Rational

structure Recipe where
  B : ℕ
  l : ℕ
  b : ℕ
  M : ℕ
  j : ℕ
  T : ℕ
  p : ℕ
  ku : ℕ
  kq : ℕ
  τ : ℚ
  z : Tests

def recipe (s : Scale) (B l : ℕ) (τ : ℚ) (z : Tests) : Recipe :=
  ⟨B,l,s.b,s.maps,s.j,s.draws,s.p,s.ku,s.kq,τ,z⟩

structure Split (n D b M T : ℕ) where
  checks : Population n
  g : Lookup.Gate D b M T
  sets : Option (Lookup.Slot M T) → Population n

variable {n D b M j T B l : ℕ} {σ c : ℝ} {τ : ℚ} {s : Scale} {z : Tests}

def small (S : Population n) : Split n D b M T :=
  ⟨∅,.direct,fun i => match i with | none => S | some _ => ∅⟩

def offsets (P : Words n D) (p : Point (Fin D)) (S : Population n) :=
  fun i : ↥S => shift P p i.val

def lists (z : Tests) (P : Words n D) (p : Point (Fin D)) (S : Population n)
    (f : Family D b M j T) : Option (Lookup.Slot M T) → Population n
  | none => ∅
  | some i => (univ.filter fun a => keep z (offsets P p S) f a i = true).image Subtype.val

def select (r : Recipe) (P : Words n D) (p : Point (Fin D)) (S : Population n) (a : Fin n) :=
  univ.image (pick (angle P p r.τ) a r.l S)

def big (r : Recipe) (P : Words n D) (p : Point (Fin D)) (S : Population n) (a : Fin n) :
    Split n D r.b r.M r.T :=
  let x := offsets P p S
  let f := build r.b r.M r.j r.T r.p r.ku r.kq r.z x p
  ⟨select r P p S a,gate r.z x p f,lists r.z P p S f⟩

def sizes (r : Recipe) (P : Words n D) (N : Region n D) (S : Population n) :
    Split n D r.b r.M r.T :=
  if (S.card:ℚ) ≤ r.z.r * N.S.card then small S
  else if h : S.Nonempty then big r P N.p S (S.min' h)
  else small S

noncomputable section

def vectors (P : Words n D) (p : Point (Fin D)) (S : Population n) :=
  fun i : ↥S => unit (points P i.val - lift p)

theorem shift_dirs (P : Words n D) (p : Point (Fin D)) (S : Population n) :
    directionsOf (offsets P p S) = vectors P p S := by
  funext i
  simp only [directionsOf,offsets,lift_shift,vectors]

theorem selections (P : Words n D) (N : Region n D) (S : Population n)
    (hs : s.TreeParams (Fintype.card (Fin D)) 1 B l σ c) (ht : (τ:ℝ) = s.τ)
    (hd : ∀ a ∈ S, ((neighbors (AtAngle (points P) (lift N.p) s.τ) S a).card:ℝ) <
      4 * (N.S.card:ℝ) / B) (hlarge : s.shrink*N.S.card < (S.card:ℝ))
    (z : Tests) (a : Fin n) :
    ∃ t : Fin l → ↥S, clean (corr (vectors P N.p S) s.τ) t ∧
      select (recipe s B l τ z) P N.p S a = univ.image (fun i => (t i).val) := by
  let q := angle P N.p τ
  let u := pick q a l S
  have he := angle_spec P N.p hs.reps.nonneg ht
  have hh (i : Fin n) (hi : i ∈ S) : ((hood q S i).card:ℝ) ≤ 4 * (N.S.card:ℝ) / B := by
    rw [hood_eq he]
    exact (hd i hi).le
  obtain ⟨hm,hc⟩ := pick_spec a S (by positivity) hh l S Subset.rfl (Scale.residual_room hs hlarge)
  let t (i : Fin l) : ↥S := ⟨u i,hm i⟩
  refine ⟨t,?_,rfl⟩
  intro i j hij h
  change s.τ < ip (unit (points P (u i)-lift N.p)) (unit (points P (u j)-lift N.p)) at h
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hh' : q (u i) (u j) = true := (he _ _).mpr h.le
    exact Bool.false_ne_true ((hc i j hlt).symm.trans hh')
  · rw [ip_comm] at h
    have hh' : q (u j) (u i) = true := (he _ _).mpr h.le
    exact Bool.false_ne_true ((hc j i hgt).symm.trans hh')

theorem lists_spec (hz : Fits z s) (hb : 0 < s.b) (hu : 0 ≤ s.u)
    (P : Words n D) (p : Point (Fin D)) (S : Population n) :
    lists z P p S (family s z (offsets P p S) p) =
      s.capLists S (vectors P p S) (plan s z (offsets P p S) p) := by
  rw [← shift_dirs]
  funext i
  cases i with
  | none => rfl
  | some i =>
    ext a
    simp only [lists,Scale.capLists,fromSubset,mem_image,mem_filter,keep_spec s hz hb hu]

theorem size_spec (P : Words n D) (N : Region n D) (S : Population n)
    (hz : Fits z s) (ht : (τ:ℝ) = s.τ) (hs : s.TreeParams (Fintype.card (Fin D)) 1 B l σ c)
    (hx : OnSphere (points P) N.S (lift N.p) N.R) (hr : 0 < (N.R:ℝ)) (hS : S ⊆ N.S)
    (hd : ∀ a ∈ S, ((neighbors (AtAngle (points P) (lift N.p) s.τ) S a).card:ℝ) <
      4 * (N.S.card:ℝ) / B) :
    let out := sizes (recipe s B l τ z) P N S
    ∃ rule : s.Rule (Fin D), s.compileGate rule = out.g ∧
      s.SizePlan 1 l (points P) (lift N.p) S out.checks rule out.sets ∧
      s.SizeSplit 1 l c (points P) N.S S out.checks rule out.sets := by
  dsimp only [sizes,recipe]
  split
  next h =>
    have hh : (S.card:ℝ) ≤ s.shrink * N.S.card := by rw [← hz.r]; exact_mod_cast h
    have he : (small (D := D) (b := s.b) (M := s.maps) (T := s.draws) S).sets =
        s.directLists S := by funext i; cases i <;> rfl
    rw [he]
    exact ⟨.direct,rfl,s.direct_split _ _ hh⟩
  next h =>
    have hl : s.shrink * N.S.card < (S.card:ℝ) := by rw [← hz.r]; exact_mod_cast lt_of_not_ge h
    have hn : S.Nonempty := card_pos.mp (by
      exact_mod_cast lt_of_le_of_lt (mul_nonneg hs.level.cap.shrink.le (Nat.cast_nonneg _)) hl)
    rw [dif_pos hn]
    let x := offsets P N.p S
    let f := plan s z x N.p
    haveI : Nonempty ↥S := hn.to_subtype
    have ha := hs.level.cap.corr_nonneg
    have hu := hs.level.cap.u_pos.le
    have hv := mul_nonneg (ha.trans hs.level.cap.ratio_lo) hu
    have hb := hs.level.dim
    have hbld := built s hz hb ha hu hv x N.p
    have hvd : directionsOf x = vectors P N.p S := shift_dirs _ _ _
    have hvalid : s.Valid (Fintype.card (Fin D)) (Fintype.card (s.Keys (Fintype.card (Fin D)) 1)) :=
      by rw [Scale.keys_card]; exact hs.level
    have hlevel : s.Level (directions 1 (lift N.p)) (directionsOf x) f := by
      apply level s hz hvalid
      · rw [hvd]
        exact fun i => ⟨_,boolean_grid (P i.val),rfl⟩
      · intro i
        change 0 < sqn (lift (shift P N.p i.val))
        rw [lift_shift,hx _ (hS i.property)]
        exact hr
      · rw [hvd]
        exact s.sparse_of_large _ _ hs hl hd
    have hg := gate_spec s hz hb hu hv x N.p
    rw [hvd] at hbld hlevel hg
    obtain ⟨t,hclean,he⟩ := selections P N S hs ht hd hl z (S.min' hn)
    have hsets := lists_spec hz hb hu P N.p S
    let rule := s.cached (lift N.p) f (vectors P N.p S)
    refine ⟨rule,hg.symm,?_⟩
    change s.SizePlan _ _ _ _ _ (select (recipe s B l τ z) P N.p S (S.min' hn)) rule
        (lists z P N.p S (family s z (offsets P N.p S) N.p)) ∧
      s.SizeSplit _ _ _ _ _ _ (select (recipe s B l τ z) P N.p S (S.min' hn)) rule
        (lists z P N.p S (family s z (offsets P N.p S) N.p))
    have hcast : univ.image (fun i => (t i).val) =
        @Finset.image (Fin l) (Fin n) (fun a b => Classical.propDecidable (a = b))
          (fun i => (t i).val) univ := by
      exact congrArg (fun d => @Finset.image (Fin l) (Fin n) d (fun i => (t i).val) univ)
        (Subsingleton.elim _ _)
    rw [he,hsets,hcast]
    refine ⟨?_,?_⟩
    · exact .caps f t hbld hclean
    · exact s.split_of_level _ _ hs hx hr hS hn hlevel hclean

end
end DetANN.Rational
