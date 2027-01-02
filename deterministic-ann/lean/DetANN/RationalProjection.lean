import DetANN.Choose

/-!
Select projection signs by rational arithmetic on the unnormalized
data vectors. The denominators from normalizing two vectors disappear
in each even power. The code uses a small quadrature for both the
tensor reference and the conditional trials.
-/
open Finset Real
namespace DetANN.Rational

abbrev Point (ι : Type*) := ι → ℚ
variable {ι K M X : Type*}

def sign (x : Bool) : ℚ := if x then 1 else -1
noncomputable def lift (x : Point ι) : Vec ι := fun i => x i

theorem cast_sign (v : Bool) : (sign v:ℝ) = bitSign v := by
  cases v <;> simp [sign,bitSign]

variable [Fintype ι] [Fintype K] [Fintype M] [Fintype X]

def dot (x y : Point ι) : ℚ := ∑ i, x i * y i
def image (A : Mat K ι) (x : Point ι) : Point K := fun k => dot (sign ∘ A k) x

theorem cast_dot (x y : Point ι) : (dot x y:ℝ) = ip (lift x) (lift y) := by
  simp [dot,ip,lift]

omit [Fintype K] in
theorem lift_image (A : Mat K ι) (x : Point ι) :
    lift (image A x) = fun k => ip (signs (A k)) (lift x) := by
  funext k
  simp [image,lift,dot,signs,ip,cast_sign]

def diff (x y : Point ι) (A : Mat K ι) :=
  dot (image A x) (image A y) / (Fintype.card K:ℚ) - dot x y

theorem cast_diff (x y : Point ι) (A : Mat K ι) :
    (diff x y A:ℝ) = ipError (lift x) (lift y) A := by
  unfold diff ipError
  rw [ip_project, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast,cast_dot,cast_dot,
    lift_image,lift_image]
  rfl

def fee (p : ℕ) (δ : ℚ) (x y : Point ι) (A : Mat K ι) :=
  (diff x y A ^ 2 / (dot x x * dot y y)) ^ p / (δ^2)^p

theorem scaled_error (x y : Vec ι) (A : Mat K ι) :
    ipError (unit x) (unit y) A ^ 2 =
      ipError x y A ^ 2 / (sqn x * sqn y) := by
  have he : ipError (unit x) (unit y) A =
      ipError x y A * (√(sqn x))⁻¹ * (√(sqn y))⁻¹ := by
    simp only [unit,ipError,project_smul,ip_smul_left,ip_smul_right]
    ring
  rw [he,mul_pow,mul_pow,inv_pow,inv_pow,sq_sqrt (sqn_nonneg x),sq_sqrt (sqn_nonneg y)]
  simp only [div_eq_mul_inv,mul_inv, mul_assoc]

theorem cast_fee (p : ℕ) (δ : ℚ) (x y : Point ι) (A : Mat K ι) :
    (fee p δ x y A:ℝ) = penalty p δ (unit (lift x)) (unit (lift y)) A := by
  rw [penalty,pow_mul,scaled_error]
  simp only [fee,Rat.cast_div,Rat.cast_pow,Rat.cast_mul,cast_diff,cast_dot,sqn]

def data (p : ℕ) (δ : ℚ) (x : X → Point ι) (A : Mat K ι) :=
  (averageQ fun i => fee p δ (x i) (x i) A) +
    averageQ fun i => averageQ fun j => fee p δ (x i) (x j) A

theorem cast_data (p : ℕ) (δ : ℚ) (x : X → Point ι) (A : Mat K ι) :
    (data p δ x A:ℝ) = dataCost p δ (fun i => unit (lift (x i))) A := by
  simp only [data,dataCost,Rat.cast_add,averageQ_cast,cast_fee]

variable [DecidableEq ι]

def errCell (A : Mat K ι) (p : Pair ι) :=
  (averageQ fun k => sign (A k p.1) * sign (A k p.2)) - if p.1 = p.2 then 1 else 0

def tensorTerm (p : Four ι) (A : Mat K ι) := errCell A p.1 * errCell A p.2

theorem cast_errCell (A : Mat K ι) (p : Pair ι) :
    (errCell A p:ℝ) = cell A p := by
  rcases p with ⟨i,j⟩
  rw [cell,entry_mean]
  simp only [errCell,Rat.cast_sub,averageQ_cast,Rat.cast_mul,cast_sign,
    apply_ite Rat.cast,Rat.cast_one,Rat.cast_zero,empirical,entry]

theorem cast_tensorTerm (p : Four ι) (A : Mat K ι) :
    (tensorTerm p A:ℝ) = quadCell p A := by
  simp only [tensorTerm,quadCell,Rat.cast_mul,cast_errCell]

variable [DecidableEq K]

def reference (l : List (K × ι)) (p : Four ι) :=
  quad l 4 (fun v => tensorTerm p (fun k i => v (k,i)))

theorem cast_reference (l : List (K × ι)) (hl : ∀ i, i ∈ l) (p : Four ι) :
    (reference l p:ℝ) = mean (quadCell (K := K) p) := by
  rw [tensor_reference p l hl]
  simp only [reference,quad_cast,cast_tensorTerm]

def tensor (l : List (K × ι)) (F : Maps M K ι) :=
  ∑ p, (averageQ (fun j => tensorTerm p (F j)) - reference l p)^2

theorem cast_tensor (l : List (K × ι)) (hl : ∀ i, i ∈ l) (F : Maps M K ι) :
    (tensor l F:ℝ) = tensorCost F := by
  rw [tensorCost,sqn_eq]
  simp only [tensor,Rat.cast_sum,Rat.cast_pow,Rat.cast_sub,averageQ_cast,
    cast_tensorTerm,cast_reference l hl,fluctuation,empirical]

def cost (l : List (K × ι)) (p : ℕ) (δ ε : ℚ) (x : X → Point ι) (v : Bits M K ι) :=
  let F : Maps M K ι := fun j k i => v (j,k,i)
  tensor l F / (δ^2/1000)^2 + (∑ j, data p δ x (F j)) / ε

theorem cast_cost (l : List (K × ι)) (hl : ∀ i, i ∈ l) (p : ℕ) (δ ε : ℚ)
    (x : X → Point ι) (v : Bits M K ι) :
    (cost l p δ ε x v:ℝ) =
      potential p δ ε (fun i => unit (lift (x i))) (asMaps M K ι v) := by
  simp only [cost,Rat.cast_add,Rat.cast_div,Rat.cast_sum,Rat.cast_pow,Rat.cast_ofNat,
    cast_tensor l hl,cast_data]
  rfl

variable [DecidableEq M]

def selectMaps (l : List (K × ι)) (positions : List (M × K × ι)) (p : ℕ)
    (δ ε : ℚ) (x : X → Point ι) :=
  minimizeBits positions (signOrder p) (cost l p δ ε x)

theorem selectMaps_spec (l : List (K × ι)) (hl : ∀ i, i ∈ l)
    (positions : List (M × K × ι)) (hp : ∀ i, i ∈ positions)
    (p : ℕ) (δ ε : ℚ) (x : X → Point ι) :
    Greedy (potential p δ ε (fun i => unit (lift (x i))) ∘ asMaps M K ι)
      univ (selectMaps l positions p δ ε x) :=
  minimizeBits_spec positions hp (cast_cost l hl p δ ε x) (order_potential _ _ _ _)

end DetANN.Rational
