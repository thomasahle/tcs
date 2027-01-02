import DetANN.RationalProjection
import DetANN.Grid

/-!
Test normalized comparisons by a sign check and a rational squared
comparison. This handles zero data images and dummy dictionary entries
using exactly the conventions of the geometric specification.
-/
open Finset Real
namespace DetANN.Rational

def reaches (c2 n m z : ℚ) : Bool :=
  if n = 0 ∨ m = 0 then decide (c2 = 0)
  else decide (0 ≤ z ∧ c2*n*m ≤ z^2)

theorem reaches_iff {c2 n m : ℚ} {c : ℝ} (hc : 0 ≤ c) (he : (c2:ℝ) = c^2)
    (hn : 0 ≤ (n:ℝ)) (hm : 0 ≤ (m:ℝ)) (z : ℚ) :
    reaches c2 n m z = true ↔ c ≤ (√(n:ℝ))⁻¹ * ((√(m:ℝ))⁻¹ * z) := by
  have heq : c2 = 0 ↔ c ≤ 0 := by
    rw [← Rat.cast_eq_zero (α := ℝ),he,sq_eq_zero_iff]
    exact ⟨fun h => h.le,fun h => le_antisymm h hc⟩
  unfold reaches
  split
  next h =>
    rcases h with rfl | rfl <;> simp [heq]
  next h =>
    push Not at h
    have hn' : 0 < (n:ℝ) := hn.lt_of_ne (by exact_mod_cast h.1.symm)
    have hm' : 0 < (m:ℝ) := hm.lt_of_ne (by exact_mod_cast h.2.symm)
    rw [decide_eq_true_eq,le_inv_mul_iff₀ (sqrt_pos_of_pos hn'),
      le_inv_mul_iff₀ (sqrt_pos_of_pos hm')]
    have he' : (√(m:ℝ)*(√(n:ℝ)*c))^2 = (↑(c2*n*m:ℚ):ℝ) := by
      rw [mul_pow,mul_pow,sq_sqrt hn,sq_sqrt hm,Rat.cast_mul,Rat.cast_mul,he]
      ring
    have hpos : 0 ≤ √(m:ℝ)*(√(n:ℝ)*c) := by positivity
    constructor
    · rintro ⟨hz,hl⟩
      apply le_of_sq_le_sq _ (by exact_mod_cast hz)
      rw [he']
      exact_mod_cast hl
    · intro hz
      have hh := pow_le_pow_left₀ hpos hz 2
      rw [he'] at hh
      exact ⟨by exact_mod_cast hpos.trans hz, by exact_mod_cast hh⟩

variable {ι J X K : Type*} [Fintype ι] [Fintype J] [Fintype X] [Fintype K]

def close (c2 : ℚ) (x y : Point ι) : Bool :=
  reaches c2 (dot x x) (dot y y) (dot x y)

theorem dot_pos (x : Point ι) : 0 ≤ (dot x x:ℝ) := by
  rw [cast_dot]
  exact sqn_nonneg _

theorem close_iff {c2 : ℚ} {c : ℝ} (hc : 0 ≤ c) (he : (c2:ℝ) = c^2)
    (x y : Point ι) :
    close c2 x y = true ↔ c ≤ ip (unit (lift x)) (unit (lift y)) := by
  rw [close,reaches_iff hc he (dot_pos x) (dot_pos y),unit,unit,ip_smul_left,ip_smul_right,
    cast_dot,cast_dot,cast_dot]
  rfl

def total (o : J → ι → Bool) : Point ι := fun i => ∑ j, sign (o j i)

omit [Fintype ι] in
theorem lift_total (o : J → ι → Bool) : lift (total o) = ∑ j, signs (o j) := by
  funext i
  simp [lift,total,signs,cast_sign,sum_apply]

def accepts (u2 : ℚ) (x : Point ι) (o : J → ι → Bool) : Bool :=
  reaches u2 (Fintype.card J) (dot x x) (dot (total o) x)

theorem accepts_iff {u2 : ℚ} {u : ℝ} (hu : 0 ≤ u) (he : (u2:ℝ) = u^2)
    (x : Point ι) (o : J → ι → Bool) :
    accepts u2 x o = true ↔ hit centre (unit (lift x)) u o := by
  rw [accepts,reaches_iff hu he (by positivity) (dot_pos x),hit,centre,unit,
    ip_smul_left,ip_smul_right,cast_dot,cast_dot,lift_total,Rat.cast_natCast]
  rfl

def live (u2 r : ℚ) (x : X → Point ι) (o : J → ι → Bool) : Bool :=
  decide (averageQ (fun i => flag (accepts u2 (x i) o)) ≤ r)

theorem live_iff {u2 : ℚ} {u : ℝ} (hu : 0 ≤ u) (he : (u2:ℝ) = u^2)
    (r : ℚ) (x : X → Point ι) (o : J → ι → Bool) :
    live u2 r x o = true ↔ ¬deleted centre (fun i => unit (lift (x i))) u r o := by
  rw [live,decide_eq_true_eq,deleted,not_lt,← Rat.cast_le (K := ℝ),averageQ_cast]
  simp only [flag_cast,accepts_iff hu he,mass]

theorem normalized_image (hk : 0 < Fintype.card K) (A : Mat K ι) (x : Point ι) :
    unit (lift (image A x)) = unit (project A (unit (lift x))) := by
  have hh : 0 < (Fintype.card K:ℝ) := by exact_mod_cast hk
  have he : project A (lift x) = (√(Fintype.card K:ℝ))⁻¹ • lift (image A x) := by
    rw [lift_image]
    funext j
    simp [project,div_eq_mul_inv,mul_comm]
  rw [normalize_project,he,unit_scale (by positivity)]

def digitValue {a : ℕ} (u : Symbol a) : ℚ := u.val - (a:ℚ)
def raw (p : Point ι) (A : Mat K ι) (key : K → Symbol (Fintype.card ι * 1)) :
    Point K := fun i => digitValue (key i) - image A p i

def book (p : Point ι) (A : Mat K ι) (key : K → Symbol (Fintype.card ι * 1)) : Point K :=
  let v := raw p A key
  if 0 < dot v v then v else fun _ => 1

variable (s : Scale)

theorem lift_raw (p : Point ι) (A : s.Map ι) (key : s.Keys (Fintype.card ι) 1) :
    lift (raw p A key) = s.raw 1 (lift p) A key := by
  funext j
  have hh := congrFun (lift_image A p) j
  simp only [lift] at hh
  simp only [raw,lift,digitValue,Rat.cast_sub,Rat.cast_natCast,hh,Scale.raw,readSymbol]

theorem normalized_book (p : Point ι) (A : s.Map ι) (key : s.Keys (Fintype.card ι) 1) :
    unit (lift (book p A key)) = s.gridBook 1 (lift p) A key := by
  have he : 0 < dot (raw p A key) (raw p A key) ↔ 0 < sqn (s.raw 1 (lift p) A key) := by
    rw [← Rat.cast_pos (K := ℝ),cast_dot,lift_raw,sqn]
  unfold book Scale.gridBook
  dsimp only
  split
  next h => rw [if_pos (he.mp h),lift_raw]
  next h =>
    rw [if_neg (mt he.mpr h)]
    apply congrArg unit
    funext j
    simp [lift]

end DetANN.Rational
