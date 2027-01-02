import DetANN.Depth
import Mathlib.Data.Nat.Log

/-!
Select t by integer comparisons, independently of c, the exponents and
the polynomial controlling D. We use the largest t with 4^(t^100) ≤ n.
This choice is slower to converge than the one in the manuscript but
keeps all asymptotic comparisons in a single scale.
-/
noncomputable section
open Real Filter Topology
namespace DetANN.Sizes

def root (N : ℕ) := Nat.findGreatest (fun t => t^100 ≤ N) N

def scale (n : ℕ) := root (Nat.log 4 n)

theorem root_le (N : ℕ) : (root N)^100 ≤ N := by
  by_cases hn : root N = 0
  · rw [hn,zero_pow (by decide : 100 ≠ 0)]
    exact Nat.zero_le _
  · exact Nat.findGreatest_of_ne_zero (P := fun t => t^100 ≤ N) (n := N) rfl hn

theorem le_root {m N : ℕ} (hm : m^100 ≤ N) : m ≤ root N :=
  Nat.le_findGreatest ((Nat.le_self_pow (by decide : 100 ≠ 0) m).trans hm) hm

theorem lt_succ (N : ℕ) : N < (root N+1)^100 := by
  by_contra! h
  have hh := le_root h
  omega

theorem scale_top : Tendsto scale atTop atTop := by
  apply tendsto_atTop.2
  intro t
  filter_upwards [eventually_ge_atTop (4^(t^100):ℕ)] with n hn
  exact le_root (Nat.le_log_of_pow_le (by decide : 1 < 4) hn)

theorem scale_lower {n : ℕ} (hn : 0 < n) :
    (scale n:ℝ)^100 ≤ log n := by
  have hh : 4^((scale n)^100) ≤ n := Nat.pow_le_of_le_log hn.ne' (root_le _)
  have he : (4:ℝ)^((scale n)^100) ≤ n := by exact_mod_cast hh
  have h4 : 1 ≤ log 4 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
    linarith [log_two_strict]
  have hl := log_le_log (by positivity) he
  rw [log_pow, Nat.cast_pow] at hl
  exact (le_mul_of_one_le_right (by positivity) h4).trans hl

theorem scale_upper {n : ℕ} (hn : 0 < n) :
    log n ≤ 2*((scale n:ℝ)+1)^100 := by
  have hh : n < 4^((scale n+1)^100) :=
    Nat.lt_pow_of_log_lt (by decide : 1 < 4) (lt_succ _)
  have he : (n:ℝ) < (4:ℝ)^((scale n+1)^100) := by exact_mod_cast hh
  have h4 : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hl := log_le_log (by positivity) he.le
  rw [log_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_one] at hl
  rw [mul_comm (2:ℝ)]
  apply hl.trans
  exact mul_le_mul_of_nonneg_left h4 (pow_nonneg (add_nonneg (Nat.cast_nonneg (scale n)) zero_le_one) 100)

theorem scale_dimension (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, (log n)^d ≤ (high (scale n):ℝ) := by
  have hh : Rate 1 (fun t : ℕ => (high t:ℝ)) (log 2) := by
    simpa [high] using binary_rate (by decide : 1 ≠ 0) 1
  have hs := ((Rate.id (by decide : 1 ≠ 0)).add (Rate.const (by decide) zero_lt_one)).pow 100
  have hr := ((Rate.const (by decide) (by norm_num : (0:ℝ)<2)).mul hs).pow d
  have he := hr.lt hh (by simp; linarith [log_two_strict])
  filter_upwards [scale_top.eventually he,eventually_gt_atTop (0:ℕ)] with n ht hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  exact (pow_le_pow_left₀ (log_nonneg hn') (scale_upper hn) _).trans ht.le

end DetANN.Sizes
