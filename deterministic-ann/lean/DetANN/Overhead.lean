import DetANN.Admissible

/-!
The local sizes are charged just once per visited node. The parameter
envelope includes the full tape space, dictionary and polynomial
expansions, even though a stored node contains much less. Every fixed
polynomial in the envelope makes a vanishing contribution to the exponent.
-/
noncomputable section
open Real Filter Topology
namespace DetANN

namespace Rate
variable {p q : ℕ} {a b : ℝ} {f : ℕ → ℝ} {u : ℕ → ℕ}

theorem promote (hf : Rate p f a) (hp : p < q) :
    Rate q f 0 := by
  have he := hf.limit.mul (pow_ratio hp)
  rw [mul_zero] at he
  refine ⟨by omega,hf.pos,he.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
  field_simp

theorem raise (hf : Rate p f a)
    (hu : Tendsto (fun t => (u t:ℝ) / (t:ℝ)^q) atTop (𝓝 b)) :
    Rate (p+q) (fun t => f t ^ u t) (a*b) := by
  refine ⟨by have := hf.order; omega,?_,(hf.limit.mul hu).congr' ?_⟩
  · filter_upwards [hf.pos] with t ht using pow_pos ht _
  · filter_upwards with t
    rw [log_pow, pow_add, div_mul_div_comm, mul_comm (log _)]

theorem nat_add {u v : ℕ → ℕ} (hu : Rate p (fun t => (u t:ℝ)) a)
    (hv : Rate p (fun t => (v t:ℝ)) b) :
    Rate p (fun t => (↑(u t + v t : ℕ):ℝ)) (Max.max a b) := by
  simpa only [Nat.cast_add] using hu.add hv

theorem nat_mul {u v : ℕ → ℕ} (hu : Rate p (fun t => (u t:ℝ)) a)
    (hv : Rate p (fun t => (v t:ℝ)) b) :
    Rate p (fun t => (↑(u t * v t : ℕ):ℝ)) (a+b) := by
  simpa only [Nat.cast_mul] using hu.mul hv

end Rate

namespace Sizes
variable {a γ : ℝ}

/-- The coarse bound on the number of radius descents is valid in
all dimensions up through high t. -/
def radDepth (t : ℕ) := 4*t^9+1

def radSlots (t : ℕ) := Scale.radiusBranch (slots t) (high t) 1

theorem rad_rate :
    Rate 4 (fun t => (↑(2*radSlots t+1:ℕ):ℝ)) (20*log 2) := by
  have hc := Rate.const (by decide : 4 ≠ 0) zero_lt_one
  have hd := Rate.const (by decide : 4 ≠ 0) (by norm_num : (0:ℝ) < 2)
  have he := (hd.mul (slots_rate.mul
    (((high_rate (by decide : 1 < 4)).mul (hd.pow 2)).add hc))).add hc
  have hn : 0 ≤ 20 * log 2 := by linarith [log_two_strict]
  simpa [radSlots,Scale.radiusBranch,distCount,max_eq_left hn,show (2:ℝ)^2=4 by norm_num] using he

theorem rad_depth_slow :
    Tendsto (fun t => (radDepth t:ℝ)/(t:ℝ)^96) atTop (𝓝 0) := by
  have h₁ := (pow_ratio (by decide : 9 < 96)).const_mul 4
  have h₂ := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (pow_top (by decide : 96 ≠ 0))
  simpa [radDepth,add_div,mul_div_assoc] using h₁.add h₂

theorem all_rad_rate :
    Rate 100 (fun t => (↑((2*radSlots t+1)^radDepth t:ℕ):ℝ)) 0 := by
  simpa only [mul_zero, Nat.cast_pow] using rad_rate.raise rad_depth_slow

/-- Single coarse bound for the bases of the direction dictionary,
the dense-group polynomial, and the moment expansions. -/
def base (t : ℕ) := 2 * high t + b t + 1

def order (t : ℕ) := b t + 1024*t^12 + 6*h t + 1

theorem base_rate : Rate 4 (fun t => (base t:ℝ)) 0 := by
  have hh := ((((Rate.const (by decide) (by norm_num : (0:ℝ)<2)).mul
    (high_rate (by decide : 1 < 4))).add (poly_rate (by decide) 32))).add
      (Rate.const (by decide) zero_lt_one)
  simpa [base,b] using hh

theorem order_slow :
    Tendsto (fun t => (order t:ℝ)/(t:ℝ)^96) atTop (𝓝 0) := by
  have h₁ := pow_ratio (by decide : 32 < 96)
  have h₂ := (pow_ratio (by decide : 12 < 96)).const_mul 1024
  have h₃ := (pow_ratio (by decide : 4 < 96)).const_mul 6
  have h₄ := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (pow_top (by decide : 96 ≠ 0))
  simpa [order,b,h,add_div,mul_div_assoc] using ((h₁.add h₂).add h₃).add h₄

theorem expansion_rate : Rate 100 (fun t => (↑(base t ^ order t:ℕ):ℝ)) 0 := by
  simpa only [mul_zero, Nat.cast_pow] using base_rate.raise order_slow

theorem tapes_rate : Rate 100 (fun t : ℕ => (↑(2^(b t*t^64):ℕ):ℝ)) 0 := by
  have hn : Tendsto (fun t : ℕ => (↑(b t*t^64:ℕ):ℝ)/(t:ℝ)^100) atTop (𝓝 0) := by
    simpa [b,←pow_add] using pow_ratio (by decide : 96 < 100)
  simpa only [Nat.cast_pow, Nat.cast_ofNat, zero_mul] using
    Rate.power (by decide : 100 ≠ 0) (by norm_num : (0:ℝ)<2) hn

/-- Counts needed to describe and construct a filter level, with the
original data population factored out. Double the first term bounds log n under
the eventual input scale choice. -/
def localSize (a γ : ℝ) (t : ℕ) :=
  (t+1)^100 + base t ^ order t + 2^(b t*t^64) + maps t + slots t +
    draws a γ t + degree a γ 1 t + degree a γ γ t

theorem local_rate (ha : Target a γ) :
    Rate 100 (fun t => (localSize a γ t:ℝ)) 0 := by
  have h₁ := ((Rate.id (by decide : 100 ≠ 0)).add (Rate.const (by decide) zero_lt_one)).pow 100
  have h₂ : Rate 100 (fun t : ℕ => (↑((t+1)^100:ℕ):ℝ)) 0 := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, max_self, mul_zero] using h₁
  have hp : 4 < 100 := by decide
  have he := (((((((h₂.nat_add expansion_rate).nat_add tapes_rate).nat_add
    (maps_rate.promote hp)).nat_add (slots_rate.promote hp)).nat_add
    ((draws_rate ha).promote hp)).nat_add ((degree_rate ha zero_le_one (by simpa using ha.energy)).promote hp)).nat_add
      ((degree_rate ha ha.gamma.le (energy_ge_sq ha.denom γ)).promote hp))
  simpa only [max_self] using he

end Sizes
end DetANN
