import DetANN.RationalTests
import DetANN.Lookup

/-!
A concrete finite search for all projection signs and cap draws at a
sparse node. The parameter inputs are natural numbers and rationals.
Proofs comparing this program with a geometric Scale appear below.
-/
open Finset
namespace DetANN.Rational

variable {α β : Type*}

def cross (xs : List α) (ys : List β) := xs.flatMap fun i => ys.map fun j => (i,j)

theorem mem_cross (xs : List α) (ys : List β) (z : α × β) :
    z ∈ cross xs ys ↔ z.1 ∈ xs ∧ z.2 ∈ ys := by
  rcases z with ⟨i,j⟩
  simp [cross]

theorem length_cross (xs : List α) (ys : List β) :
    (cross xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [cross]
  | cons i l ih =>
    rw [show cross (i::l) ys = ys.map (Prod.mk i) ++ cross l ys from rfl,
      List.length_append,List.length_map,ih,List.length_cons,Nat.add_mul,one_mul,add_comm]

def tapes (j b : ℕ) : List (Tape j (Fin b)) :=
  List.ofFn fun w : Fin (2^(j*b)) => fun i k =>
    decide ((finFunctionFinEquiv.symm w (finProdFinEquiv (i,k))).val = 1)

theorem tapes_all {j b : ℕ} (o : Tape j (Fin b)) : o ∈ tapes j b := by
  let f (z : Fin (j*b)) : Fin 2 :=
    if o (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2 then 1 else 0
  apply List.mem_ofFn.mpr
  refine ⟨finFunctionFinEquiv f,?_⟩
  funext i k
  simp only [Equiv.symm_apply_apply,f]
  cases o i k <;> decide

theorem tapes_length (j b : ℕ) : (tapes j b).length = 2^(j*b) := by
  simp [tapes]

/-- δ and ε are the projection tolerances. The cap and correlation
thresholds are supplied as rational squares. -/
structure Tests where
  δ : ℚ
  ε : ℚ
  r : ℚ
  u2 : ℚ
  v2 : ℚ
  a2 : ℚ

structure Fits (z : Tests) (s : Scale) : Prop where
  δ : (z.δ:ℝ) = s.δ
  ε : (z.ε:ℝ) = s.ε
  r : (z.r:ℝ) = s.shrink
  u : (z.u2:ℝ) = s.u^2
  v : (z.v2:ℝ) = (s.γ*s.u)^2
  a : (z.a2:ℝ) = s.a^2

variable {D b M j T : ℕ} {X : Type*} [Fintype X]

structure Family (D b M j T : ℕ) where
  signs : Vector (Lookup.Matrix D b) M
  centres : Vector (Vector (Lookup.Matrix b j) T) M

def Family.bits (f : Family D b M j T) : Bits (Fin M) (Fin b) (Fin D) :=
  fun i => ((f.signs.get i.1).get i.2.1).get i.2.2

def Family.caps (f : Family D b M j T) (i : Fin M) (l : Fin T) : Tape j (Fin b) :=
  fun s k => (((f.centres.get i).get l).get s).get k

def Family.matrix (f : Family D b M j T) (i : Fin M) : Mat (Fin b) (Fin D) :=
  fun k r => f.bits (i,k,r)

def signFamily (b M p : ℕ) (z : Tests) (x : X → Point (Fin D)) :=
  let l := cross (List.finRange b) (List.finRange D)
  selectMaps l (cross (List.finRange M) l) p z.δ z.ε x

def event (z : Tests) (x : X → Point (Fin D)) (c : Point (Fin D))
    (A : Mat (Fin b) (Fin D)) (w : ℚ) (key : Fin b → Symbol (Fintype.card (Fin D) * 1))
    (o : Tape j (Fin b)) :=
  accepts w (book c A key) o && live z.u2 z.r (fun i => image A (x i)) o

def table (j T ku kq : ℕ) (z : Tests) (x : X → Point (Fin D)) (c : Point (Fin D))
    (A : Mat (Fin b) (Fin D)) :=
  chooseAll (fun _ _ => false) (tapes j b)
    (drawScore (event z x c A z.u2) (event z x c A z.v2)
      (fun i l => close z.a2 (book c A i) (book c A l)) ku kq) (List.finRange T)

def build (b M j T p ku kq : ℕ) (z : Tests) (x : X → Point (Fin D)) (c : Point (Fin D)) :
    Family D b M j T :=
  let v := signFamily b M p z x
  let matrices := Vector.ofFn fun i : Fin M =>
    Vector.ofFn fun k : Fin b => Vector.ofFn fun r : Fin D => v (i,k,r)
  let bits : Bits (Fin M) (Fin b) (Fin D) :=
    fun s => ((matrices.get s.1).get s.2.1).get s.2.2
  let draws := Vector.ofFn fun i : Fin M =>
    let selected := table j T ku kq z x c (fun k r => bits (i,k,r))
    Vector.ofFn fun l : Fin T => Lookup.freeze (selected l)
  ⟨matrices,draws⟩

variable (s : Scale)

def family (z : Tests) (x : X → Point (Fin D)) (c : Point (Fin D)) :=
  build s.b s.maps s.j s.draws s.p s.ku s.kq z x c

def plan (z : Tests) (x : X → Point (Fin D)) (c : Point (Fin D)) : s.Plan (Fin D) :=
  ⟨(family s z x c).bits,(family s z x c).caps⟩

noncomputable section

def directionsOf (x : X → Point (Fin D)) := fun i => unit (lift (x i))

theorem event_iff {z : Tests} (hz : Fits z s) (hb : 0 < s.b) (hu : 0 ≤ s.u)
    (x : X → Point (Fin D)) (c : Point (Fin D)) (A : s.Map (Fin D))
    {w : ℚ} {t : ℝ} (ht : 0 ≤ t) (hw : (w:ℝ) = t^2)
    (key : s.Keys (Fintype.card (Fin D)) 1) (o : s.Outcome) :
    event z x c A w key o = true ↔
      s.live A (directionsOf x) (s.gridBook 1 (lift c) A key) t o := by
  have he : (fun i => unit (lift (image A (x i)))) = images A (directionsOf x) := by
    funext i
    exact normalized_image (by simpa using hb) A (x i)
  rw [event,Bool.and_eq_true,accepts_iff ht hw,normalized_book s,live_iff hu hz.u,
    he,hz.r]
  rfl

theorem built {z : Tests} (hz : Fits z s) (hb : 0 < s.b)
    (ha : 0 ≤ s.a) (hu : 0 ≤ s.u) (hv : 0 ≤ s.γ*s.u)
    (x : X → Point (Fin D)) (c : Point (Fin D)) :
    s.Built (directionsOf x) (s.gridBook 1 (lift c)) (plan s z x c) := by
  unfold plan Family.bits Family.caps
  simp only [family,build,Lookup.freeze,Lookup.get_fn]
  constructor
  · have hh := selectMaps_spec (cross (List.finRange s.b) (List.finRange D))
      (by intro i; simp [mem_cross]) (cross (List.finRange s.maps)
        (cross (List.finRange s.b) (List.finRange D))) (by intro i; simp [mem_cross])
      s.p z.δ z.ε x
    rw [hz.δ,hz.ε] at hh
    exact hh
  · intro i
    let A : s.Map (Fin D) := fun k r => signFamily s.b s.maps s.p z x (i,k,r)
    have hc (j l : s.Keys (Fintype.card (Fin D)) 1) :
        close z.a2 (book c A j) (book c A l) = true ↔
        s.a ≤ ip (s.gridBook 1 (lift c) A j) (s.gridBook 1 (lift c) A l) := by
      rw [close_iff ha hz.a,normalized_book s,normalized_book s]
    exact minimizeDraws_spec (event_iff s hz hb hu x c A hu hz.u)
      (event_iff s hz hb hu x c A hv hz.v) hc s.ku s.kq
      (fun _ _ => false) (tapes s.j s.b) tapes_all (List.finRange s.draws)
      (fun _ => List.mem_finRange _)

/-- Coverage, both degree bounds and the size bound for the particular
rational construction on a sparse list of displacement vectors. -/
theorem level [Nonempty X] {z : Tests} (hz : Fits z s)
    (hs : s.Valid (Fintype.card (Fin D)) (Fintype.card (s.Keys (Fintype.card (Fin D)) 1)))
    (x : X → Point (Fin D)) (c : Point (Fin D))
    (hg : ∀ i, directions 1 (lift c) (directionsOf x i))
    (hx : ∀ i, 0 < sqn (lift (x i))) (hp : pairs (corr (directionsOf x) s.τ) ≤ s.sparse) :
    s.Level (directions 1 (lift c)) (directionsOf x) (plan s z x c) := by
  have ha := hs.cap.corr_nonneg
  have hu := hs.cap.u_pos.le
  have hv := mul_nonneg (ha.trans hs.cap.ratio_lo) hu
  exact s.level_of_built hs (s.grid_dictionary hs.dim 1 (lift c))
    (fun i => sqn_unit (hx i)) hg hp (built s hz hs.dim ha hu hv x c)

end
end DetANN.Rational
