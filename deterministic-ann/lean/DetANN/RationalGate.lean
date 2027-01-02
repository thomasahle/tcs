import DetANN.RationalPlan

/-!
Materialize the bit tables in rational arithmetic and identify both
the compiled gate and each stored-point decision.
-/
open Finset
namespace DetANN.Rational

variable {D b M j T : ℕ} {X : Type*} [Fintype X]

def mask (z : Tests) (x : X → Point (Fin D)) (f : Family D b M j T)
    (i : Lookup.Slot M T) : Bool :=
  live z.u2 z.r (fun a => image (f.matrix i.1) (x a)) (f.caps i.1 i.2)

def keep (z : Tests) (x : X → Point (Fin D)) (f : Family D b M j T)
    (a : X) (i : Lookup.Slot M T) : Bool :=
  let v := image (f.matrix i.1) (x a)
  decide (0 < dot v v) && (accepts z.u2 v (f.caps i.1 i.2) && mask z x f i)

def gateBit (z : Tests) (c : Point (Fin D)) (f : Family D b M j T)
    (liveBits : Lookup.Slot M T → Bool) (i : Fin M) (l : Fin T) (a : Lookup.Address D b) :=
  let v := raw c (f.matrix i) (finFunctionFinEquiv.symm a)
  liveBits (i,l) && (decide (0 < dot v v) && accepts z.v2 v (f.caps i l))

def gate (z : Tests) (x : X → Point (Fin D)) (c : Point (Fin D))
    (f : Family D b M j T) : Lookup.Gate D b M T :=
  .caps (Vector.ofFn fun i => Lookup.freeze (f.matrix i))
    (Vector.ofFn fun i => Vector.ofFn fun l =>
      Vector.ofFn (gateBit z c f (mask z x f) i l))

noncomputable section
variable (s : Scale) {z : Tests}

theorem mask_spec (hz : Fits z s) (hb : 0 < s.b) (hu : 0 ≤ s.u)
    (x : X → Point (Fin D)) (c : Point (Fin D)) (i : s.Index) :
    mask z x (family s z x c) i = true ↔
      ¬deleted centre (images (s.projMap (plan s z x c) i.1) (directionsOf x))
        s.u s.shrink ((plan s z x c).tapes i.1 i.2) := by
  let A := (family s z x c).matrix i.1
  have he : (fun a => unit (lift (image A (x a)))) = images A (directionsOf x) := by
    funext a
    exact normalized_image (by simpa using hb) A (x a)
  rw [mask,live_iff hu hz.u,hz.r,he]
  rfl

theorem keep_spec (hz : Fits z s) (hb : 0 < s.b) (hu : 0 ≤ s.u)
    (x : X → Point (Fin D)) (c : Point (Fin D)) (a : X) (i : s.Index) :
    keep z x (family s z x c) a i = true ↔ s.update (plan s z x c) (directionsOf x) a i := by
  let A := (family s z x c).matrix i.1
  have he := normalized_image (by simpa using hb : 0 < Fintype.card (Fin s.b)) A (x a)
  simp only [keep,Bool.and_eq_true, decide_eq_true_eq,accepts_iff hu hz.u,mask_spec s hz hb hu]
  rw [← Rat.cast_pos (K := ℝ),cast_dot]
  change 0 < sqn (lift (image A (x a))) ∧ _ ↔ _
  rw [← Scale.normalized_pos, he, Scale.normalized_pos]
  rfl

theorem gateBit_spec (hz : Fits z s) (hv : 0 ≤ s.γ*s.u)
    (x : X → Point (Fin D)) (c : Point (Fin D))
    (u : s.Index → Bool) (i : Fin s.maps) (l : Fin s.draws) (a : Lookup.Address D s.b) :
    gateBit z c (family s z x c) u i l a = s.cellBit (lift c) (plan s z x c) u i l a := by
  apply Bool.eq_iff_iff.mpr
  simp only [gateBit,Bool.and_eq_true,decide_eq_true_eq,accepts_iff hv hz.v,
    Scale.cellBit, Scale.normalized_pos]
  rw [← Rat.cast_pos (K := ℝ),cast_dot,lift_raw s]
  rfl

theorem gate_spec (hz : Fits z s) (hb : 0 < s.b) (hu : 0 ≤ s.u) (hv : 0 ≤ s.γ*s.u)
    (x : X → Point (Fin D)) (c : Point (Fin D)) :
    gate z x c (family s z x c) =
      s.compileGate (s.cached (lift c) (plan s z x c) (directionsOf x)) := by
  open scoped Classical in
    have hm : mask z x (family s z x c) = fun i => decide
        (¬ deleted centre (images (s.projMap (plan s z x c) i.1) (directionsOf x))
          s.u s.shrink ((plan s z x c).tapes i.1 i.2)) := by
      funext i
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      exact mask_spec s hz hb hu x c i
    rw [gate,hm,Scale.cached,Scale.compileGate]
    congr 1
    apply congrArg Vector.ofFn
    funext i
    apply congrArg Vector.ofFn
    funext l
    apply congrArg Vector.ofFn
    funext a
    exact gateBit_spec s hz hv x c _ i l a

end
end DetANN.Rational
