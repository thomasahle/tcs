import DetANN.Hamming

/-!
Logarithmic growth rates for positive quantities indexed by the integer
scale t. The normalization is t^p. In particular p = 4 gives the cap rate.
The sum and ceiling rules include rates equal to zero.
-/
noncomputable section
open Real Filter Topology
namespace DetANN

theorem cast_top : Tendsto (fun t : ℕ => (t:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

theorem pow_top {p : ℕ} (hp : p ≠ 0) :
    Tendsto (fun t : ℕ => (t:ℝ)^p) atTop atTop :=
  (tendsto_pow_atTop hp).comp cast_top

theorem pow_ratio {p q : ℕ} (hpq : p < q) :
    Tendsto (fun t : ℕ => (t:ℝ)^p / (t:ℝ)^q) atTop (𝓝 0) := by
  apply (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop
    (pow_top (show q-p ≠ 0 by omega))).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have h : (t:ℝ)^q = t^p * t^(q-p) := by rw [← pow_add, Nat.add_sub_of_le hpq.le]
  rw [h]
  field_simp

theorem rate_log_zero {p : ℕ} (hp : p ≠ 0) :
    Tendsto (fun t : ℕ => log t / (t:ℝ)^p) atTop (𝓝 0) := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_log_atTop.comp (pow_top hp))
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp
  have hh := h.div_const (p:ℝ)
  rw [zero_div] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
  simp only [Function.comp_apply, pow_one, exp_neg, exp_log (by positivity : 0 < (t:ℝ)^p)]
  rw [log_pow]
  field_simp

theorem log_two_strict : (1:ℝ)/2 < log 2 := by
  have h := log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹) (by norm_num)
  rw [log_inv] at h
  linarith

structure Rate (p : ℕ) (f : ℕ → ℝ) (r : ℝ) : Prop where
  order : p ≠ 0
  pos : ∀ᶠ t in atTop, 0 < f t
  limit : Tendsto (fun t => log (f t) / (t:ℝ)^p) atTop (𝓝 r)

namespace Rate

variable {p : ℕ} {f g : ℕ → ℝ} {a b : ℝ}

theorem const (hp : p ≠ 0) (ha : 0 < a) : Rate p (fun _ => a) 0 :=
  ⟨hp, Eventually.of_forall (fun _ => ha), tendsto_const_nhds.div_atTop (pow_top hp)⟩

theorem id (hp : p ≠ 0) : Rate p (fun t => t) 0 :=
  ⟨hp, cast_top.eventually (eventually_gt_atTop 0), rate_log_zero hp⟩

theorem congr (hf : Rate p f a) (he : ∀ᶠ t in atTop, f t = g t) : Rate p g a := by
  refine ⟨hf.order, ?_, hf.limit.congr' ?_⟩
  · filter_upwards [hf.pos,he] with t ht h using h ▸ ht
  · filter_upwards [he] with t h
    rw [h]

theorem mul (hf : Rate p f a) (hg : Rate p g b) :
    Rate p (fun t => f t * g t) (a+b) := by
  refine ⟨hf.order, ?_, (hf.limit.add hg.limit).congr' ?_⟩
  · filter_upwards [hf.pos,hg.pos] with t h k using mul_pos h k
  · filter_upwards [hf.pos,hg.pos] with t h k
    rw [log_mul h.ne' k.ne', add_div]

theorem div (hf : Rate p f a) (hg : Rate p g b) :
    Rate p (fun t => f t / g t) (a-b) := by
  refine ⟨hf.order, ?_, (hf.limit.sub hg.limit).congr' ?_⟩
  · filter_upwards [hf.pos,hg.pos] with t h k using div_pos h k
  · filter_upwards [hf.pos,hg.pos] with t h k
    rw [log_div h.ne' k.ne', sub_div]

theorem pow (hf : Rate p f a) (k : ℕ) :
    Rate p (fun t => f t ^ k) (k*a) := by
  refine ⟨hf.order, ?_, (hf.limit.const_mul (k:ℝ)).congr' ?_⟩
  · filter_upwards [hf.pos] with t h using pow_pos h k
  · filter_upwards with t
    rw [log_pow, mul_div_assoc]

theorem squeeze (hf : Rate p f a) (hg : Rate p g a) {h : ℕ → ℝ}
    (h₁ : ∀ᶠ t in atTop, f t ≤ h t) (h₂ : ∀ᶠ t in atTop, h t ≤ g t) :
    Rate p h a := by
  have hh : ∀ᶠ t in atTop, 0 < h t := by
    filter_upwards [hf.pos,h₁] with t ht he using ht.trans_le he
  refine ⟨hf.order,hh,tendsto_of_tendsto_of_tendsto_of_le_of_le' hf.limit hg.limit ?_ ?_⟩
  · filter_upwards [hf.pos,h₁] with t ht he
    exact div_le_div_of_nonneg_right (log_le_log ht he) (by positivity)
  · filter_upwards [hh,h₂] with t ht he
    exact div_le_div_of_nonneg_right (log_le_log ht he) (by positivity)

theorem max (hf : Rate p f a) (hg : Rate p g b) :
    Rate p (fun t => Max.max (f t) (g t)) (Max.max a b) := by
  refine ⟨hf.order, ?_, (hf.limit.max hg.limit).congr' ?_⟩
  · filter_upwards [hf.pos] with t ht using ht.trans_le (le_max_left _ _)
  · filter_upwards [hf.pos,hg.pos] with t ht hu
    rcases le_total (f t) (g t) with h | h
    · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right (log_le_log ht h)
        (by positivity : 0 ≤ (t:ℝ)^p))]
    · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right (log_le_log hu h)
        (by positivity : 0 ≤ (t:ℝ)^p))]

theorem add (hf : Rate p f a) (hg : Rate p g b) :
    Rate p (fun t => f t + g t) (Max.max a b) := by
  have h := hf.max hg
  have h₂ := (const hf.order (by norm_num : (0:ℝ) < 2)).mul h
  rw [zero_add] at h₂
  apply h.squeeze h₂
  · filter_upwards [hf.pos,hg.pos] with t ht hu
    exact max_le (by linarith) (by linarith)
  · filter_upwards with t
    linarith [le_max_left (f t) (g t), le_max_right (f t) (g t)]

theorem ceil (hf : Rate p f a) (ha : 0 ≤ a) :
    Rate p (fun t => (⌈f t⌉₊:ℝ)) a := by
  have h := hf.add (const hf.order zero_lt_one)
  rw [max_eq_left ha] at h
  apply hf.squeeze h (Eventually.of_forall fun _ => Nat.le_ceil _)
  filter_upwards [hf.pos] with t ht using (Nat.ceil_lt_add_one ht.le).le

theorem lt (hf : Rate p f a) (hg : Rate p g b) (h : a < b) :
    ∀ᶠ t in atTop, f t < g t := by
  filter_upwards [hf.limit.eventually_lt hg.limit h, hf.pos,hg.pos] with t ht hu hv
  by_contra! hle
  exact (not_le_of_gt ht) (div_le_div_of_nonneg_right (log_le_log hv hle) (by positivity))

theorem exp (hp : p ≠ 0)
    (h : Tendsto (fun t => f t / (t:ℝ)^p) atTop (𝓝 a)) :
    Rate p (fun t => Real.exp (f t)) a :=
  ⟨hp,Eventually.of_forall (fun _ => exp_pos _),by simpa only [log_exp]⟩

theorem power (hp : p ≠ 0) {x : ℝ} (hx : 0 < x) {n : ℕ → ℕ}
    (hn : Tendsto (fun t => (n t:ℝ) / (t:ℝ)^p) atTop (𝓝 a)) :
    Rate p (fun t => x ^ n t) (a * log x) := by
  refine ⟨hp,Eventually.of_forall fun _ => pow_pos hx _, (hn.mul_const (log x)).congr' ?_⟩
  filter_upwards with t
  rw [log_pow, div_mul_eq_mul_div]

end Rate
end DetANN
