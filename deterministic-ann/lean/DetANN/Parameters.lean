import DetANN.Rate

/-!
One concrete sequence of finite parameters, uniform in all dimensions
D ≤ 2^t. This uses a common map count and a common upper bound on the
dictionary logarithm for every D. These choices cost o(t^4) in the log
of a branching degree. The ceilings below specify sufficient budgets.
-/
noncomputable section
open Real Filter Topology
namespace DetANN.Sizes

structure Target (a γ : ℝ) : Prop where
  pos : 0 < a
  lt : a < 1
  lo : a ≤ γ
  hi : a*γ ≤ 1

variable {a γ : ℝ}

theorem Target.denom (h : Target a γ) : 0 < 1-a^2 := denom_pos h.pos.le h.lt
theorem Target.gamma (h : Target a γ) : 0 < γ := h.pos.trans_le h.lo
theorem Target.energy (h : Target a γ) : 1 ≤ DetANN.energy a γ := energy_ge_one h.denom γ
theorem Target.data (h : Target a γ) : 0 ≤ updateExp a γ := sub_nonneg.mpr h.energy
theorem Target.query (h : Target a γ) : 0 ≤ queryExp a γ := sub_nonneg.mpr (energy_ge_sq h.denom γ)

def high (t : ℕ) := 2^t
def maps (t : ℕ) := 2^(t^2)
def h (t : ℕ) := t^4
def b (t : ℕ) := t^32
def slots (t : ℕ) := 4 * 2^(20*h t)
def tol (t : ℕ) : ℝ := 1/(t:ℝ)^4
def err (t : ℕ) : ℝ := 1/(2:ℝ)^(20*h t)
def sparse (t : ℕ) : ℝ := 1/(2:ℝ)^(18*h t)
def sigma (t : ℕ) : ℝ := 2/(t:ℝ)^2
def shrink (t : ℕ) : ℝ := 1/(1+1/(t:ℝ))^(t*h t)
def mesh (a : ℝ) (t : ℕ) := ⌊a*(t:ℝ)^2⌋₊
def rounded (a : ℝ) (t : ℕ) := (mesh a t:ℝ)/(t:ℝ)^2
def cutoff (a : ℝ) (t : ℕ) := rounded a t - 4/(t:ℝ)^2
def gap (γ : ℝ) := 4 + 4/γ
def threshold (t : ℕ) := √2 * (t:ℝ)^2
def reach (a γ : ℝ) (t : ℕ) :=
  (threshold t + gap (rounded γ t)) * √(energy (cutoff a t) (rounded γ t))
def success (a γ : ℝ) (t : ℕ) := lowerHit (reach a γ t) / 2
/-- An upper bound on the negative log joint mass. Its leading
    term is the required energy times t^4. -/
def logBudget (a γ : ℝ) (t : ℕ) : ℝ :=
  let C := gap (rounded γ t)
  energy (cutoff a t) (rounded γ t) *
    ((t:ℝ)^4 + (2*C+8)*(t:ℝ)^2 + C^2 + 4*C + 2)

def inflation (a γ : ℝ) (t : ℕ) := (1+1/(t:ℝ))^((t+1)*⌈logBudget a γ t⌉₊)
def draws (a γ : ℝ) (t : ℕ) : ℕ := ⌈16 * (maps t:ℝ) * inflation a γ t⌉₊
def hitBound (w : ℝ) (t : ℕ) := 1/(1+1/(t:ℝ))^(t*(mesh w t)^2)
def degree (a γ w : ℝ) (t : ℕ) : ℕ :=
  ⌈4 * (draws a γ t:ℝ) * hitBound w t + 8*(maps t:ℝ)⌉₊

def parameters (a γ : ℝ) (t : ℕ) : Scale where
  b := b t
  maps := maps t
  p := h t
  j := t^64
  k := t^2
  draws := draws a γ t
  ku := degree a γ 1 t
  kq := degree a γ γ t
  δ := tol t
  ε := err t
  τ := tol t
  sparse := sparse t
  u := threshold t
  a := cutoff a t
  γ := rounded γ t
  ξ := 8 * tol t
  shrink := shrink t
  margin := gap (rounded γ t)
  radius := reach a γ t
  prob := success a γ t
  logSize := maps t

theorem tol_pos {t : ℕ} (ht : 0 < t) : 0 < tol t := by unfold tol; positivity
theorem shrink_pos (t : ℕ) : 0 < shrink t := by unfold shrink; positivity
theorem shrink_lt {t : ℕ} (ht : 0 < t) : shrink t < 1 := by
  unfold shrink
  rw [div_lt_iff₀ (by positivity), one_mul]
  exact one_lt_pow₀ (by simp; positivity) (by unfold h; positivity)

theorem maps_pos (t : ℕ) : 0 < maps t := by unfold maps; positivity
theorem success_pos (a γ : ℝ) (t : ℕ) : 0 < success a γ t := by
  unfold success lowerHit
  positivity

theorem threshold_sq (t : ℕ) : threshold t ^ 2 / 2 = (t:ℝ)^4 := by
  rw [threshold, mul_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem rounded_le (ha : 0 ≤ a) (t : ℕ) : rounded a t ≤ a := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simpa [rounded] using ha
  rw [rounded,div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

theorem rounded_lim (ha : 0 ≤ a) : Tendsto (rounded a) atTop (𝓝 a) := by
  have hs : Tendsto (fun t : ℕ => a - 1/(t:ℝ)^2) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).sub
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (pow_top (by decide : 2 ≠ 0)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hs tendsto_const_nhds _
    (Eventually.of_forall (rounded_le ha))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
  rw [rounded,le_div_iff₀ (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity)]
  unfold mesh
  linarith [Nat.lt_floor_add_one (a*(t:ℝ)^2)]

theorem cutoff_lim (ha : 0 ≤ a) : Tendsto (cutoff a) atTop (𝓝 a) := by
  simpa [cutoff] using (rounded_lim ha).sub
    ((tendsto_const_nhds (x := (4:ℝ))).div_atTop (pow_top (by decide : 2 ≠ 0)))

theorem rounded_one {t : ℕ} (ht : 0 < t) : rounded 1 t = 1 := by
  unfold rounded mesh
  rw [one_mul,← Nat.cast_pow, Nat.floor_natCast, Nat.cast_pow,div_self (by positivity)]

theorem cutoff_target (h : Target a γ) :
    ∀ᶠ t in atTop, Target (cutoff a t) (rounded γ t) := by
  filter_upwards [(cutoff_lim h.pos.le).eventually_const_lt h.pos] with t ht
  have le : cutoff a t ≤ rounded a t := sub_le_self _ (by positivity)
  have he := le.trans (rounded_le h.pos.le t)
  have hl : rounded a t ≤ rounded γ t := by
    unfold rounded mesh
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (Nat.floor_mono (mul_le_mul_of_nonneg_right h.lo (sq_nonneg _)))) (sq_nonneg _)
  exact ⟨ht,he.trans_lt h.lt,le.trans hl,
    (mul_le_mul he (rounded_le h.gamma.le t) (ht.le.trans (le.trans hl)) h.pos.le).trans h.hi⟩

/-- A constant times t^p in a base-two exponent. -/
theorem binary_rate {p : ℕ} (hp : p ≠ 0) (k : ℕ) :
    Rate p (fun t => (2:ℝ)^(k*t^p)) (k*log 2) := by
  apply Rate.power hp (by norm_num)
  apply (tendsto_const_nhds (x := (k:ℝ))).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
  rw [Nat.cast_mul, Nat.cast_pow]
  field_simp

theorem maps_rate_two : Rate 2 (fun t => (maps t:ℝ)) (log 2) := by
  simpa [maps] using binary_rate (by decide : 2 ≠ 0) 1

theorem maps_rate : Rate 4 (fun t => (maps t:ℝ)) 0 := by
  have h : Rate 4 (fun t : ℕ => (2:ℝ)^(t^2)) (0 * log 2) :=
    Rate.power (by decide) (by norm_num) (by simpa using pow_ratio (by decide : 2 < 4))
  simpa [maps] using h

theorem high_rate {p : ℕ} (hp : 1 < p) : Rate p (fun t => (high t:ℝ)) 0 := by
  have h : Rate p (fun t : ℕ => (2:ℝ)^t) (0 * log 2) :=
    Rate.power (by omega) (by norm_num) (by simpa using pow_ratio hp)
  simpa [high] using h

theorem err_rate : Rate 4 err (-(20*log 2)) := by
  unfold err
  simpa [h] using (Rate.const (by decide : 4 ≠ 0) zero_lt_one).div
    (binary_rate (by decide) 20)

theorem sparse_rate : Rate 4 sparse (-(18*log 2)) := by
  unfold sparse
  simpa [h] using (Rate.const (by decide : 4 ≠ 0) zero_lt_one).div
    (binary_rate (by decide) 18)

theorem slots_rate : Rate 4 (fun t => (slots t:ℝ)) (20*log 2) := by
  simpa [slots,h] using (Rate.const (by decide : 4 ≠ 0) (show (0:ℝ) < 4 by norm_num)).mul
    (binary_rate (by decide) 20)

end DetANN.Sizes
