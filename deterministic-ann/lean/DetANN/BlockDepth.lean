import DetANN.BlockScale

/-!
The dimension shrinks in its logarithm. The approximation losses
add along a single path, even though all subproblems are searched.
-/
open Real
namespace DetANN.Blocks

variable {p s k : ℕ}

def budget (p : ℕ) := 2^(26*p+17)
def loss (p k : ℕ) : ℚ := (k:ℚ)*(66*(size p:ℚ)^2*tolerance p)

theorem budget_eq (p : ℕ) : budget p = 2048 * batches p * (size p)^2 := by
  rw [budget,batches,size,show (2048:ℕ) = 2^11 from rfl,← pow_mul,← pow_add,← pow_add]
  congr 1
  omega

theorem budget_pos (p : ℕ) : 0 < budget p := Nat.two_pow_pos _

def Enough (p s k : ℕ) := (s:ℝ)*(15/16:ℝ)^k ≤ 192*p

theorem enough (hp : 0 < p) (hs : s ≤ limit p) : Enough p s (depth p) := by
  have hh : (s:ℝ) ≤ 2*((2:ℝ)^p)^2 := by unfold limit size at hs; exact_mod_cast hs
  have he : (15/16:ℝ)^64 ≤ 1/4 := by norm_num
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  unfold Enough depth
  rw [pow_mul]
  apply le_trans (mul_le_mul hh (pow_le_pow_left₀ (by positivity) he p) (by positivity)
    (by positivity))
  rw [← pow_mul,mul_comm p 2,pow_mul, mul_assoc,← mul_pow]
  norm_num
  linarith

theorem Enough.done (hs : Enough p s 0) : s ≤ 192*p := by
  unfold Enough at hs
  rw [pow_zero,mul_one] at hs
  exact_mod_cast hs

theorem Enough.step (he : Enough p s (k+1)) (hp : 0 < p) (hs : 192*p < s) :
    Enough p (nextDim s) k := by
  have hh : 16*nextDim s ≤ 15*s := by unfold nextDim; omega
  have hr : (16:ℝ)*nextDim s ≤ 15*(s:ℝ) := by exact_mod_cast hh
  unfold Enough at *
  apply le_trans _ he
  rw [pow_succ',← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem loss_nonneg (p k : ℕ) : 0 ≤ (loss p k:ℝ) := by
  rw [loss]
  push_cast
  have := tolerance_pos p
  positivity

theorem loss_step {c : ℝ} (hc : c ≤ size p) (hs : s ≤ limit p) (k : ℕ) :
    (loss p k:ℝ) + (1+c+2*(height p s:ℝ)) * tolerance p ≤ loss p (k+1) := by
  have hh : (height p s:ℝ) ≤ 32*(size p:ℝ)^2 := by exact_mod_cast height_le hs
  have hp : (1:ℝ) ≤ size p := by exact_mod_cast size_pos p
  have h : 1+c+2*(height p s:ℝ) ≤ 66*(size p:ℝ)^2 := by nlinarith
  unfold loss
  push_cast
  linarith [mul_le_mul_of_nonneg_right h (tolerance_pos p).le]

theorem loss_final (hp : 13 ≤ p) : (loss p (depth p):ℝ) ≤ 1/(size p:ℝ)^8 := by
  have h₁ : 4224 ≤ size p := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hp
    unfold size
    omega
  have h₂ : (p:ℝ) ≤ size p := by exact_mod_cast (Nat.lt_two_pow_self (n := p)).le
  have h₃ : (4224:ℝ) ≤ size p := by exact_mod_cast h₁
  have h₀ : (0:ℝ) < size p := by linarith
  unfold loss depth
  push_cast
  rw [tolerance_cast]
  field_simp
  nlinarith

end DetANN.Blocks
