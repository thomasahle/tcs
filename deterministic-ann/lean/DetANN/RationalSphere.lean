import DetANN.Pick
import DetANN.RationalGate

/-!
Input lists, distances and subsphere centres for the executable builder.
R denotes the squared radius throughout. Children use the original
Boolean words and have the same indices as their parents.
-/
open Finset
namespace DetANN.Rational

abbrev Words (n D : ℕ) := Fin n → Fin D → Bool
abbrev Population (n : ℕ) := Finset (Fin n)
abbrev Radius (B D : ℕ) := RadiusSlot B (Fintype.card (Fin D)) 1

structure Region (n D : ℕ) where
  S : Population n
  p : Point (Fin D)
  R : ℚ

variable {n D B : ℕ}

def word (x : Fin D → Bool) : Point (Fin D) := fun i => flag (x i)

def shift (P : Words n D) (p : Point (Fin D)) (a : Fin n) : Point (Fin D) :=
  word (P a) - p

def angle (P : Words n D) (p : Point (Fin D)) (τ : ℚ) (a b : Fin n) :=
  close (τ^2) (shift P p a) (shift P p b)

def residual (P : Words n D) (p : Point (Fin D)) (τ : ℚ) (B : ℕ) (S : Population n) :=
  findPivots (angle P p (τ/2)) S.card B S.card S

def radial (P : Words n D) (τ : ℚ) (N : Region n D) (G : Population n)
    (i : Radius B D) : Region n D :=
  match place G i.1 with
  | none => ⟨∅,N.p,0⟩
  | some a =>
    let θ := 1 - (i.2.val:ℚ)/(2*N.R)
    ⟨N.S.filter (fun y => angle P N.p (τ/2) a y = true ∧ hamming (P a) (P y) = i.2.val),
      N.p + θ • shift P N.p a, N.R*(1-θ^2)⟩

noncomputable section

def points (P : Words n D) := fun i => embed (P i)

theorem lift_word (x : Fin D → Bool) : lift (word x) = embed x := by
  funext i
  cases h : x i <;> simp [lift,word,flag,embed,h]

theorem lift_shift (P : Words n D) (p : Point (Fin D)) (a : Fin n) :
    lift (shift P p a) = points P a - lift p := by
  rw [points,← lift_word]
  funext i
  simp [shift,lift]

theorem lift_next (P : Words n D) (p : Point (Fin D)) (θ : ℚ) (a : Fin n) :
    lift (p + θ • shift P p a) = lift p + (θ:ℝ) • (points P a-lift p) := by
  rw [← lift_shift]
  funext i
  simp [lift]

theorem angle_spec (P : Words n D) (p : Point (Fin D))
    {τ : ℚ} {t : ℝ} (ht : 0 ≤ t) (he : (τ:ℝ) = t) (a b : Fin n) :
    angle P p τ a b = true ↔ AtAngle (points P) (lift p) t a b := by
  rw [angle,close_iff ht (by rw [Rat.cast_pow,he]),lift_shift,lift_shift,AtAngle]

theorem half_spec (P : Words n D) (p : Point (Fin D))
    {τ : ℚ} {t : ℝ} (ht : 0 ≤ t) (he : (τ:ℝ) = t) (a b : Fin n) :
    angle P p (τ/2) a b = true ↔ AtAngle (points P) (lift p) (t/2) a b :=
  angle_spec P p (by positivity) (by simp [he]) _ _

theorem radial_eq (P : Words n D) (N : Region n D) (G : Population n)
    {τ : ℚ} {t : ℝ} (ht : 0 ≤ t) (he : (τ:ℝ) = t) (i : Radius B D) :
    (radial P τ N G i).S = radialLists (points P) N.S (lift N.p) t 1 (place G) i := by
  ext y
  cases ha : place G i.1 with
  | none => simp [radial,radialLists,ha]
  | some a =>
    simp [radial,radialLists,ha,half_spec P N.p ht he,points,← hamming_eq_sqn]

theorem radial_empty (P : Words n D) (N : Region n D) (G : Population n)
    (τ : ℚ) {i : Radius B D} (h : place G i.1 = none) :
    (radial P τ N G i).S = ∅ := by simp [radial,h]

theorem radial_small (P : Words n D) (N : Region n D) {G : Population n}
    (hg : G ⊆ N.S) {τ : ℚ} {t : ℝ} (ht : 0 ≤ t) (he : (τ:ℝ) = t)
    (hx : OnSphere (points P) N.S (lift N.p) N.R) (hr : 0 < (N.R:ℝ))
    (i : Radius B D) (hi : (radial P τ N G i).S.Nonempty) :
    let N' := radial P τ N G i
    OnSphere (points P) N'.S (lift N'.p) N'.R ∧
      (N'.R:ℝ) ≤ N.R * radiusRatio t := by
  intro N'
  cases ha : place G i.1 with
  | none => exact (hi.ne_empty (radial_empty P N G τ ha)).elim
  | some a =>
    let θ := 1 - (i.2.val:ℚ)/(2*N.R)
    have hθ (y : Fin n) (hy : y ∈ N'.S) :
        y ∈ N.S ∧ t/2 ≤ (θ:ℝ) ∧
          ip (unit (points P a-lift N.p)) (unit (points P y-lift N.p)) = θ := by
      change y ∈ (radial P τ N G i).S at hy
      simp only [radial_eq P N G ht he,radialLists,mem_filter] at hy
      obtain ⟨hm,b,hb,hb',hy'⟩ := hy
      rw [ha] at hb
      cases hb
      have hh := spherical_ip hr (hx a (hg (place_in ha))) (hx y hm) hy'
      have hθ' : (θ:ℝ) = 1 - i.2.val/(2*(N.R:ℝ)) := by simp [θ]
      exact ⟨hm,hb'.trans (hh.trans hθ'.symm).le,hh.trans hθ'.symm⟩
    have hp : lift N'.p = lift N.p + (θ:ℝ) • (points P a - lift N.p) := by
      simpa only [N',radial,ha,θ] using lift_next P N.p θ a
    have hR : (N'.R:ℝ) = (N.R:ℝ)*(1-(θ:ℝ)^2) := by simp [N',radial,ha,θ]
    rw [hp,hR]
    constructor
    · intro y hy
      exact subsphere hr (hx _ (hg (place_in ha))) (hx y (hθ y hy).1) (hθ y hy).2.2
    · obtain ⟨y,hy⟩ := hi
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left
        (pow_le_pow_left₀ (by positivity) (hθ y hy).2.1 2) 1) hr.le

theorem radial_spec (P : Words n D) (N : Region n D)
    {τ : ℚ} {t : ℝ} (ht : 0 ≤ t) (he : (τ:ℝ) = t) (hb : 0 < B)
    (hne : N.S.Nonempty) :
    let pair := residual P N.p τ B N.S
    let T := pair.1
    let G := pair.2
    let L := fun i : Radius B D => (radial P τ N G i).S
    RadialPlan (points P) (lift N.p) t N.S T L ∧ T ⊆ N.S ∧ G ⊆ N.S ∧
      (∀ a ∈ N.S, a ∈ T ∨ ∃ i, a ∈ L i) ∧ (∀ i, L i ⊆ N.S) ∧
      ∀ a ∈ T, ((neighbors (AtAngle (points P) (lift N.p) t) T a).card:ℝ) <
        4 * (N.S.card:ℝ) / B := by
  intro pair T G L
  have hm (a b : Fin n) : AtAngle (points P) (lift N.p) t a b →
      AtAngle (points P) (lift N.p) (t/2) a b := fun h => (by linarith : t/2 ≤ t).trans h
  have htrace : PeelTrace (AtAngle (points P) (lift N.p) t)
      (AtAngle (points P) (lift N.p) (t/2)) (N.S.card/B) (4*N.S.card/B) N.S T G :=
    findPivots_trace (half_spec P N.p ht he) hm (card_pos.mpr hne) hb _ _ le_rfl
  obtain ⟨hs,hg,hl,hc,hd⟩ := htrace.bound hb hne
  have hL : L = radialLists (points P) N.S (lift N.p) t 1 (place G) :=
    funext (radial_eq P N G ht he)
  refine ⟨⟨G,place G,htrace,fun _ => place_all hl,fun _ _ => place_in,hL⟩,
    hs,hg,?_,?_,hd⟩
  · intro a ha
    rcases hc a ha with h | ⟨x,hx,hxa⟩
    · exact Or.inl h
    obtain ⟨i,hi⟩ := place_all hl hx
    obtain ⟨k,hk⟩ := grid_distance (boolean_grid (P x)) (boolean_grid (P a))
    right
    refine ⟨(i,k),?_⟩
    simp only [hL,radialLists,mem_filter]
    exact ⟨ha,x,hi,hxa,hk⟩
  · intro i a ha
    simp only [hL,radialLists,mem_filter] at ha
    exact ha.1

end
end DetANN.Rational
