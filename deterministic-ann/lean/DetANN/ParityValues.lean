import DetANN.Exposure

/-!
Initial and final values of the parity tests. If the distinguished
coordinate belongs to the difference set we only need the trivial
bound one. Its test is still performed, with that coordinate removed.
-/
noncomputable section
open Finset
namespace DetANN.Parity

variable {T I B : Type*} [DecidableEq T] [DecidableEq I] [DecidableEq B]
variable [Fintype I] [Fintype B] [Nonempty B]

def Matches (x y : I → Bool) (a : Option I) := ∀ i, a = some i → x i = y i

def characteristic (B : Type*) [Fintype B] (f : ℕ) : ℝ :=
  (1-2/(Fintype.card B:ℝ))^f

def firstValue (B : Type*) [Fintype B] (x y : I → Bool) (a : Option I) : ℝ :=
  match a with
  | none => characteristic B (hamming x y)
  | some _ => -characteristic B (hamming x y)

def lastValue (x y : I → Bool) (a : Option I) (g : I → B) : ℝ :=
  match a with
  | none => 1-2*(hamming (encode g x) (encode g y):ℝ)/Fintype.card B
  | some i => 2 * diff (encode g x (g i)) (encode g y (g i)) - 1

variable {x y : I → Bool} {a : Option I}

omit [Fintype I] [Fintype B] [Nonempty B] in
theorem factor_split (ha : Matches x y a) (b : B) (i : I) (u : B) :
    factor x y a b i u =
      (if a = some i then (if u = b then 1 else 0) else 1) * factor x y none b i u := by
  by_cases h : a = some i
  · have he : negBit (x i)*negBit (y i) = 1 := by rw [ha i h]; cases y i <;> norm_num [negBit]
    simp [factor,h,he]
  simp [factor,h]

omit [Fintype I] in
theorem avg_factor (ha : Matches x y a) (b : B) (i : I) :
    (average (factor x y a b i):ℝ) =
      (if a = some i then 1/(Fintype.card B:ℝ) else 1) *
      (if x i ≠ y i then 1-2/(Fintype.card B:ℝ) else 1) := by
  have hp : (0:ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  rw [average_cast]
  by_cases he : a = some i
  · have hi := ha i he
    simp [mean,factor,he,hi,apply_ite Rat.cast]
  have hu (u : B) : (factor x y a b i u:ℝ) =
      1 - (if u = b then 2 * diff (x i) (y i) else 0) := by
    by_cases h : u = b <;> simp [factor,he,h,sign_diff]
  simp only [mean,hu,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    sum_ite_eq',mem_univ,if_true,if_neg he,one_mul,mul_one]
  by_cases h : x i = y i <;> simp [diff,h,hp.ne']
  field_simp

theorem initial (ha : Matches x y a) (h : T × I → B) (t : T) :
    (stat x y a ∅ h t:ℝ) = firstValue B x y a := by
  have hf : (∏ i, if x i ≠ y i then 1-2/(Fintype.card B:ℝ) else 1) =
      characteristic B (hamming x y) := by
    rw [← prod_filter,prod_const,characteristic,dist_card]
  have hp : (0:ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  simp only [stat,partialFactor,notMem_empty,if_false,Rat.cast_mul,Rat.cast_sum,
    Rat.cast_prod,avg_factor ha,prod_mul_distrib,hf,sum_const,card_univ,nsmul_eq_mul]
  cases a <;> simp [weight,firstValue]

omit [Fintype B] [Nonempty B] in
theorem bucket_sign (x y : I → Bool) (g : I → B) (b : B) :
    (↑(∏ i, factor x y none b i (g i)):ℝ) =
      1-2*diff (encode g x b) (encode g y b) := by
  rw [← sign_diff,encode,encode,sign_bit,sign_bit,← Rat.cast_mul,← prod_mul_distrib]
  simp [bucket,prod_filter,factor]

omit [Fintype B] [Nonempty B] in
theorem product_full (ha : Matches x y a) (g : I → B) (b : B) :
    (↑(∏ i, factor x y a b i (g i)):ℝ) =
      (∏ i, if a = some i then (if g i = b then (1:ℝ) else 0) else 1) *
      (1-2*diff (encode g x b) (encode g y b)) := by
  simp only [factor_split ha,prod_mul_distrib,Rat.cast_mul,bucket_sign]
  simp [apply_ite Rat.cast]

theorem final_value [Fintype T] (ha : Matches x y a) (h : T × I → B) (t : T) :
    (stat x y a univ h t:ℝ) = lastValue x y a (fun i => h (t,i)) := by
  have hp : (0:ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  simp only [stat,partialFactor,mem_univ,if_true,Rat.cast_mul,Rat.cast_sum,
    product_full ha (fun i => h (t,i))]
  cases a with
  | none =>
    simp [weight,lastValue,dist_eq,sum_sub_distrib,← mul_sum]
    field_simp
  | some i =>
    have he (j : I) : some i = some j ↔ j = i := by simp [eq_comm]
    simp [weight,lastValue,he,ite_mul]

omit [Nonempty B] in
theorem omit_coordinate (x y : I → Bool) (i : I) (s : Finset (T × I)) (h : T × I → B) (t : T) :
    stat x y (some i) s h t = stat x (Function.update y i (x i)) (some i) s h t := by
  have hh (b : B) (j : I) :
      factor x y (some i) b j = factor x (Function.update y i (x i)) (some i) b j := by
    funext u
    by_cases h : j = i
    · simp [factor,h]
    · simp [factor,h]
  simp only [stat,hh]

end DetANN.Parity
