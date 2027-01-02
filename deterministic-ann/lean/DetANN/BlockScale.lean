import DetANN.BlockStep
import DetANN.Rate

/-!
Explicit dyadic block dimensions and parameters. Start at dimension
2^s with s ≤ 2N² and log₂ n ≤ N, where N = 2^p. Every split stops
at dimension ≤ N^192 or reduces the base-two logarithm by a constant
factor. The product test uses only inverse powers of two.
-/
open Real
namespace DetANN.Blocks

def size (p : ℕ) := 2^p
def width (s : ℕ) := 2^(s/8)
def nextDim (s : ℕ) := s - s/8
def limit (p : ℕ) := 2*(size p)^2
def batches (p : ℕ) := 2^(24*p+6)
def height (p s : ℕ) := 24*p + 6 + s/8
def depth (p : ℕ) := 64*p
def tolerance (p : ℕ) := 1/(size p:ℚ)^12
def target (p : ℕ) := tolerance p ^ 2 / 4
def multiplier (p s : ℕ) := target p / (4*(width s:ℚ)^5)

abbrev Row (s : ℕ) := Fin (2^nextDim s)
abbrev Col (s : ℕ) := Fin (width s)
abbrev Batch (p : ℕ) := Fin (batches p)
abbrev Slot (p s : ℕ) := Batch p × Col s

instance width_ne (s : ℕ) : NeZero (width s) := ⟨(Nat.two_pow_pos _).ne'⟩
instance batch_ne (p : ℕ) : NeZero (batches p) := ⟨(Nat.two_pow_pos _).ne'⟩

theorem dimension (s : ℕ) : 2^nextDim s * width s = 2^s := by
  rw [width,← pow_add,show nextDim s + s/8 = s by unfold nextDim; omega]

theorem arity (p s : ℕ) : batches p * width s = 2^height p s := by
  rw [batches,width,← pow_add,height]

theorem size_pos (p : ℕ) : 0 < size p := Nat.two_pow_pos _
theorem width_pos (s : ℕ) : 0 < width s := Nat.two_pow_pos _
theorem batches_pos (p : ℕ) : 0 < batches p := Nat.two_pow_pos _
theorem batch_pow (p : ℕ) : batches p = 64 * (size p)^24 := by
  rw [batches,add_comm,pow_add,mul_comm 24,pow_mul,size]
  rfl

variable {p s n : ℕ}

theorem height_le (hs : s ≤ limit p) : height p s ≤ 32*(size p)^2 := by
  have hh : p < size p := Nat.lt_two_pow_self
  have h₁ := Nat.le_self_pow (by decide : 2 ≠ 0) (size p)
  unfold height
  unfold limit at hs
  omega

theorem large_enough (hp : 0 < p) (h : 192*p < s) :
    128 * (size p)^2 * (128 * (size p)^48 * (width s)^5) ≤ 2^s := by
  unfold size width
  rw [show (128:ℕ) = 2^7 from rfl,← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add,
    ← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem log_tests (hn : 0 < n) (hn' : n ≤ 2^size p) (hs : s ≤ limit p) :
    log (Fintype.card (Test (Batch p) (Col s) (Fin n))) < 128 * (size p:ℝ)^2 := by
  have hh : log (n:ℝ) ≤ (size p:ℝ) * log 2 := by
    have hu := log_le_log (show (0:ℝ) < n by positivity)
      (by exact_mod_cast hn' : (n:ℝ) ≤ (2:ℝ)^(size p))
    rwa [log_pow] at hu
  have hc : Fintype.card (Test (Batch p) (Col s) (Fin n)) =
      2 * (2^height p s * (2^height p s * (n*n))) := by
    simp [Test,Batch,Col,arity]
  have h₁ : (height p s:ℝ) ≤ 32*(size p:ℝ)^2 := by exact_mod_cast height_le hs
  have h₂ : (1:ℝ) ≤ size p := by exact_mod_cast size_pos p
  have h₃ : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hu := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) (height p s))
  have hv := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) (size p))
  rw [hc]
  push_cast
  repeat rw [log_mul (by positivity) (by positivity)]
  rw [log_pow]
  nlinarith

theorem tolerance_cast (p : ℕ) : (tolerance p:ℝ) = 1/(size p:ℝ)^12 := by simp [tolerance]
theorem target_cast (p : ℕ) : (target p:ℝ) = (tolerance p:ℝ)^2/4 := by simp [target]
theorem multiplier_cast (p s : ℕ) :
    (multiplier p s:ℝ) = (target p:ℝ)/(4*(width s:ℝ)^5) := by simp [multiplier]

theorem tolerance_pos (p : ℕ) : 0 < (tolerance p:ℝ) := by
  have := size_pos p
  rw [tolerance_cast]
  positivity

theorem adequate (hp : 0 < p) (hn : 0 < n) (hn' : n ≤ 2^size p)
    (hs : s ≤ limit p) (hl : 192*p < s) :
    Adequate (Row s) (Col s) (Batch p) (Fin n)
      (multiplier p s) (target p) (tolerance p) := by
  have hn₀ : (1:ℝ) ≤ size p := by exact_mod_cast size_pos p
  have hm₀ : (1:ℝ) ≤ width s := by exact_mod_cast width_pos s
  have hn₁ : (0:ℝ) < size p := zero_lt_one.trans_le hn₀
  have hm₁ : (0:ℝ) < width s := zero_lt_one.trans_le hm₀
  have hb : (0:ℝ) < target p := by rw [target_cast]; have := tolerance_pos p; positivity
  have ha : (0:ℝ) < multiplier p s := by rw [multiplier_cast]; positivity
  refine ⟨Fintype.card_pos,⟨ha,?_,?_,?_⟩,hb.le,?_,(tolerance_pos p).le,?_⟩
  · rw [Fintype.card_fin,multiplier_cast,target_cast,tolerance_cast]
    field_simp
    have h₁ := one_le_pow₀ (n := 2) hm₀
    have h₂ := one_le_pow₀ (n := 24) hn₀
    nlinarith
  · rw [Fintype.card_fin,multiplier_cast]
    exact le_of_eq (by field_simp)
  · apply (log_tests hn hn' hs).trans_le
    rw [Fintype.card_fin,Fintype.card_fin,multiplier_cast,target_cast,tolerance_cast]
    have he : (↑(2 ^ nextDim s:ℕ):ℝ) * width s = (2:ℝ)^s := by
      exact_mod_cast dimension s
    have hh : 128 * (size p:ℝ)^2 * (128 * (size p:ℝ)^48 * (width s:ℝ)^5) ≤ (2:ℝ)^s := by
      exact_mod_cast large_enough hp hl
    field_simp
    apply le_of_mul_le_mul_right _ hm₁
    linarith only [he,hh]
  · rw [target_cast]
    linarith [sq_nonneg (tolerance p:ℝ)]
  · rw [Fintype.card_fin,batch_pow,tolerance_cast]
    push_cast
    field_simp
    norm_num

end DetANN.Blocks
