import DetANN.Uniform
import DetANN.Conditioning
import DetANN.Tuples

/-!
Select all the projection signs by one conditional-expectation objective.
The pointwise norm guarantee ranges over the whole sphere, whereas the two
small error fractions are required separately for each map on the data.
-/
noncomputable section
open Real Finset
open scoped Classical
namespace DetANN

abbrev Bits (M K ι : Type*) := (M × K × ι) → Bool

def asMaps (M K ι : Type*) : Bits M K ι ≃ Maps M K ι :=
  (Equiv.curry M (K × ι) Bool).trans (Equiv.piCongrRight fun _ => Equiv.curry K ι Bool)

variable {ι K M X : Type*} [Fintype ι] [Fintype K] [Fintype M] [Fintype X]

def ipError (x y : Vec ι) (A : Mat K ι) :=
  ip (project A x) (project A y) - ip x y

def penalty (p : ℕ) (δ : ℝ) (x y : Vec ι) (A : Mat K ι) :=
  ipError x y A ^ (2*p) / (δ^2)^p

def rowBudget (p b : ℕ) (δ : ℝ) := (rowCost p / b / δ^2)^p

def dataCost (p : ℕ) (δ : ℝ) (x : X → Vec ι) (A : Mat K ι) :=
  (mean fun i => penalty p δ (x i) (x i) A) +
  mean fun i => mean fun j => penalty p δ (x i) (x j) A

def potential [DecidableEq ι] [DecidableEq K] (p : ℕ) (δ ε : ℝ) (x : X → Vec ι) (F : Maps M K ι) :=
  tensorCost F / (δ^2/1000)^2 + (∑ j, dataCost p δ x (F j)) / ε

def potentialBound (d b m p : ℕ) (δ ε : ℝ) :=
  tensorBound d m / (δ^2/1000)^2 + (m:ℝ) * (2 * rowBudget p b δ) / ε

structure ProjectionParams (d b m p : ℕ) (δ ε : ℝ) : Prop where
  order : 0 < p
  tol : 0 < δ
  small : δ ≤ 1/5
  error : 0 < ε
  variance : rowCost 1 / b + δ^2/1000 ≤ δ^2 / 100
  bound : potentialBound d b m p δ ε < 1

structure Guarantees (F : Maps M K ι) (x : X → Vec ι) (δ ε : ℝ) : Prop where
  uniform (z : Vec ι) : sqn z = 1 → mass (fun j => distorted δ z (F j)) ≤ 1/100
  norms (j : M) : mass (fun i => distorted δ (x i) (F j)) ≤ ε
  cross (j : M) : pairs (fun i l => δ < |ipError (x i) (x l) (F j)|) ≤ ε

variable {p : ℕ} {δ ε : ℝ}

theorem penalty_nonneg (p : ℕ) (δ : ℝ) (x y : Vec ι) (A : Mat K ι) :
    0 ≤ penalty p δ x y A :=
  div_nonneg ((even_two_mul p).pow_nonneg _) (by positivity)

theorem dataCost_nonneg (p : ℕ) (δ : ℝ) (x : X → Vec ι) (A : Mat K ι) :
    0 ≤ dataCost p δ x A :=
  add_nonneg (mean_nonneg fun _ => penalty_nonneg _ _ _ _ _)
    (mean_nonneg fun _ => mean_nonneg fun _ => penalty_nonneg _ _ _ _ _)

theorem violation (p : ℕ) (hδ : 0 < δ) {x y : Vec ι} {A : Mat K ι}
    (h : δ < |ipError x y A|) : 1 ≤ penalty p δ x y A := by
  rw [penalty, le_div_iff₀ (by positivity), one_mul, ← pow_mul]
  exact (pow_le_pow_left₀ hδ.le h.le (2*p)).trans_eq ((even_two_mul p).pow_abs _)

theorem data_bounds (p : ℕ) (hδ : 0 < δ) (x : X → Vec ι) (A : Mat K ι) :
    mass (fun i => distorted δ (x i) A) ≤ dataCost p δ x A ∧
    pairs (fun i l => δ < |ipError (x i) (x l) A|) ≤ dataCost p δ x A := by
  have hd : 0 ≤ mean (fun i => penalty p δ (x i) (x i) A) :=
    mean_nonneg fun _ => penalty_nonneg _ _ _ _ _
  have hp : 0 ≤ mean (fun i => mean fun l => penalty p δ (x i) (x l) A) :=
    mean_nonneg fun _ => mean_nonneg fun _ => penalty_nonneg _ _ _ _ _
  constructor
  · apply le_trans _ (le_add_of_nonneg_right hp)
    rw [← one_mul (mass _)]
    exact markov (fun _ => penalty_nonneg _ _ _ _ _) fun i h => violation p hδ h
  · apply le_trans _ (le_add_of_nonneg_left hd)
    rw [pairs, ← one_mul (mass _), ← mean_prod_type
      (fun z : X × X => penalty p δ (x z.1) (x z.2) A)]
    exact markov (fun _ => penalty_nonneg _ _ _ _ _) fun i h => violation p hδ h

variable [DecidableEq ι] [DecidableEq K] [DecidableEq M] [Nonempty K]

theorem penalty_average (hp : 0 < p) (δ : ℝ) {x y : Vec ι} (hx : sqn x = 1) (hy : sqn y = 1) :
    mean (penalty (K := K) p δ x y) ≤ rowBudget p (Fintype.card K) δ := by
  unfold penalty rowBudget ipError
  rw [mean_div, div_pow]
  exact div_le_div_of_nonneg_right (projection_moment hp hx hy) (by positivity)

theorem dataCost_average [Nonempty X] (hp : 0 < p) (δ : ℝ)
    {x : X → Vec ι} (hx : ∀ i, sqn (x i) = 1) :
    mean (dataCost (K := K) p δ x) ≤ 2 * rowBudget p (Fintype.card K) δ := by
  let B := rowBudget p (Fintype.card K) δ
  have he (i j : X) : mean (penalty (K := K) p δ (x i) (x j)) ≤ B :=
    penalty_average hp δ (hx i) (hx j)
  unfold dataCost
  rw [mean_add, two_mul]
  apply add_le_add
  · rw [mean_comm (fun A : Mat K ι => fun i => penalty p δ (x i) (x i) A)]
    exact (mean_mono (fun i => he i i)).trans_eq (mean_const B)
  · rw [mean_comm (fun A : Mat K ι => fun i => mean fun j => penalty p δ (x i) (x j) A)]
    apply le_trans _ (mean_const (Ω := X) B).le
    apply mean_mono
    intro i
    rw [mean_comm (fun A : Mat K ι => fun j => penalty p δ (x i) (x j) A)]
    exact (mean_mono (he i)).trans_eq (mean_const B)

variable [Nonempty M] [Nonempty X]

theorem potential_average (hp : 0 < p) (δ : ℝ) (hε : 0 < ε)
    {x : X → Vec ι} (hx : ∀ i, sqn (x i) = 1) :
    mean (potential (M := M) (K := K) p δ ε x) ≤
      potentialBound (Fintype.card ι) (Fintype.card K) (Fintype.card M) p δ ε := by
  unfold potential potentialBound
  rw [mean_add, mean_div, mean_div, mean_sum]
  have ht := tensor_average (ι := ι) (K := K) (M := M)
  refine add_le_add (div_le_div_of_nonneg_right ht (sq_nonneg (δ^2/1000)))
    (div_le_div_of_nonneg_right ?_ hε.le)
  calc
    _ ≤ ∑ _j : M, 2 * rowBudget p (Fintype.card K) δ := by
      apply sum_le_sum
      intro j _
      rw [mean_pi_one j (dataCost p δ x)]
      exact dataCost_average hp δ hx
    _ = _ := by simp

omit [DecidableEq M] [Nonempty M] [Nonempty X] in
theorem guarantees_of_lt {x : X → Vec ι} {F : Maps M K ι}
    (params : ProjectionParams (Fintype.card ι) (Fintype.card K) (Fintype.card M) p δ ε)
    (h : potential p δ ε x F < 1) : Guarantees F x δ ε := by
  have hδ := params.tol
  have hε := params.error
  have hn : 0 ≤ ∑ j, dataCost p δ x (F j) := sum_nonneg fun _ _ => dataCost_nonneg _ _ _ _
  unfold potential at h
  have ht : tensorCost F ≤ (δ^2/1000)^2 := by
    have hu := div_nonneg hn hε.le
    rw [← div_le_one (by positivity : 0 < (δ^2/1000)^2)]
    exact (le_add_of_nonneg_right hu).trans h.le
  have hd (j : M) : dataCost p δ x (F j) ≤ ε := by
    apply le_trans (single_le_sum (f := fun i => dataCost p δ x (F i))
      (fun _ _ => dataCost_nonneg _ _ _ _) (mem_univ j))
    rw [← div_le_one hε]
    have hu : 0 ≤ tensorCost F / (δ^2/1000)^2 :=
      div_nonneg (sqn_nonneg _) (sq_nonneg _)
    exact (le_add_of_nonneg_left hu).trans h.le
  refine ⟨?_, fun j => (data_bounds p hδ x (F j)).1.trans (hd j),
    fun j => (data_bounds p hδ x (F j)).2.trans (hd j)⟩
  intro z hz
  have hb := (distortion_mass F hδ (by positivity) ht hz).trans params.variance
  apply le_of_mul_le_mul_left _ (pow_pos hδ 2)
  exact hb.trans_eq (by ring)

theorem projection_of_greedy
    (params : ProjectionParams (Fintype.card ι) (Fintype.card K) (Fintype.card M) p δ ε)
    {x : X → Vec ι} (hx : ∀ i, sqn (x i) = 1)
    {b : Bits M K ι} (hb : Greedy (potential p δ ε x ∘ asMaps M K ι) univ b) :
    Guarantees (asMaps M K ι b) x δ ε := by
  let f := potential p δ ε x ∘ asMaps M K ι
  have h : mean f = mean (potential (M := M) (K := K) p δ ε x) :=
    mean_equiv (asMaps M K ι) _
  exact guarantees_of_lt params (((greedy_bound hb).trans_eq h).trans_lt
    ((potential_average params.order δ params.error hx).trans_lt params.bound))

/-- All signs, including the choices across maps, come from a single greedy trace. -/
theorem projection_family
    (params : ProjectionParams (Fintype.card ι) (Fintype.card K) (Fintype.card M) p δ ε)
    {x : X → Vec ι} (hx : ∀ i, sqn (x i) = 1) :
    ∃ b : Bits M K ι, Greedy (potential p δ ε x ∘ asMaps M K ι) univ b ∧
      Guarantees (asMaps M K ι b) x δ ε := by
  let f := potential p δ ε x ∘ asMaps M K ι
  obtain ⟨b, hb⟩ := exists_greedy f univ
  exact ⟨b,hb,projection_of_greedy params hx hb⟩

end DetANN
