import DetANN.ProjectionRates

/-!
Verification of the scalar hypotheses. The single scale is admissible
for every Boolean input dimension up to 2^t, for all sufficiently large t.
-/
noncomputable section
open Real Filter Topology
namespace DetANN.Sizes

variable {a γ c : ℝ}

theorem dictionary_room :
    ∀ᶠ t in atTop, ∀ D ≤ high t, b t * (2*D+1) ≤ maps t := by
  have hr := (poly_rate (by decide : 2 ≠ 0) 32).mul
    (((Rate.const (by decide) (by norm_num : (0:ℝ) < 2)).mul
      (high_rate (by decide : 1 < 2))).add (Rate.const (by decide) zero_lt_one))
  filter_upwards [hr.lt maps_rate_two (by simp; linarith [log_two_strict])] with t hh
  intro D hD
  apply le_trans (Nat.mul_le_mul_left _ (show 2*D+1 ≤ 2*high t+1 by omega))
  unfold b
  exact_mod_cast hh.le

theorem dictionary_log {D t : ℕ} (hh : b t * (2*D+1) ≤ maps t) :
    (↑((2*(D*1)+1)^b t:ℕ):ℝ) ≤ exp (maps t) := by
  have hd : (t:ℝ)^32 * (2*(D:ℝ)+1) ≤ maps t := by unfold b at hh; exact_mod_cast hh
  rw [mul_one, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
    ← log_le_log_iff (by positivity) (exp_pos _), log_pow, log_exp, b, Nat.cast_pow]
  apply le_trans _ hd
  exact mul_le_mul_of_nonneg_left
    (by linarith [log_le_sub_one_of_pos (by positivity : 0 < 2*(D:ℝ)+1)]) (by positivity)

theorem reach_ok (ha : Target a γ) :
    ∀ᶠ t in atTop, 0 < reach a γ t ∧
      (threshold t + gap (rounded γ t))^2 * energy (cutoff a t) (rounded γ t) ≤ reach a γ t ^ 2 := by
  filter_upwards [cutoff_target ha] with t ht
  have he : 0 < energy (cutoff a t) (rounded γ t) := zero_lt_one.trans_le ht.energy
  have hg : 0 < gap (rounded γ t) := by linarith [(gap_ok ht).1]
  have hu : 0 ≤ threshold t := by unfold threshold; positivity
  unfold reach
  exact ⟨by positivity,by rw [mul_pow,sq_sqrt he.le]⟩

theorem table_budgets {t : ℕ} (h : Target (cutoff a t) (rounded γ t)) (ht : 0 < t) :
    8 * (maps t:ℝ) ≤ (draws a γ t:ℝ) * success a γ t ∧
    4 * (draws a γ t:ℝ) * exp (-(threshold t ^ 2 / 2)) + 8*(maps t:ℝ) ≤
      degree a γ 1 t ∧
    4 * (draws a γ t:ℝ) * exp (-((rounded γ t*threshold t)^2 / 2)) + 8*(maps t:ℝ) ≤
      degree a γ γ t := by
  have hk (w : ℝ) :
      4*(draws a γ t:ℝ)*exp (-((rounded w t*threshold t)^2/2)) + 8*(maps t:ℝ)
        ≤ degree a γ w t :=
    (add_le_add_left (mul_le_mul_of_nonneg_left (hit_upper w ht) (by positivity)) _).trans
      (Nat.le_ceil _)
  exact ⟨sufficient_draws h ht,by simpa only [rounded_one ht,one_mul] using hk 1,hk γ⟩

theorem table_ok (ha : Target a γ) :
    ∀ᶠ t in atTop, ∀ D ≤ high t,
      CapParams (t^64) (t^2) ((2*(D*1)+1)^b t) (draws a γ t)
        (degree a γ 1 t) (degree a γ γ t) (threshold t) (cutoff a t) (rounded γ t)
        (8*tol t) (shrink t) (gap (rounded γ t)) (reach a γ t) (success a γ t) (maps t) := by
  filter_upwards [dictionary_room,cutoff_target ha,reach_repeats ha,reach_ok ha,
    live_success ha,eventually_gt_atTop (0:ℕ)] with t hd hc hr hm hp ht
  intro D hD
  have hg := gap_ok hc
  obtain ⟨ht₁,ht₂,ht₃⟩ := table_budgets hc ht
  exact ⟨by positivity,by positivity,by unfold threshold; positivity,
    hc.pos.le,hc.lt,hc.lo,hc.hi,mul_nonneg (by norm_num) (tol_pos ht).le,shrink_pos _,
    hg.1,hg.2,hm.1,hm.2,hr,hp,dictionary_log (hd D hD),by exact_mod_cast maps_pos t,ht₁,ht₂,ht₃⟩

theorem few_ok :
    ∀ᶠ t : ℕ in atTop, ((↑(t^2:ℕ)):ℝ)^2 * (sparse t+3*err t) ≤ shrink t ^ 2/2 := by
  have hh := ((poly_rate (by decide : 4 ≠ 0) 2).pow 2).mul
    (sparse_rate.add ((Rate.const (by decide) (by norm_num : (0:ℝ)<3)).mul err_rate))
  have hr := (shrink_rate.pow 2).div (Rate.const (by decide) (by norm_num : (0:ℝ) < 2))
  have he := hh.lt hr (by
    simp only [Nat.cast_ofNat, mul_zero, zero_add]
    exact max_lt (by linarith [log_two_strict]) (by linarith [log_two_strict]))
  filter_upwards [he] with t ht
  rw [Nat.cast_pow]
  exact ht.le

theorem level_ok (ha : Target a γ) :
    ∀ᶠ t in atTop, ∀ D ≤ high t,
      (parameters a γ t).Valid D ((2*(D*1)+1)^(parameters a γ t).b) := by
  filter_upwards [projection_ok,table_ok ha,few_ok,eventually_gt_atTop (0:ℕ)]
    with t hp hc hf ht
  intro D hd
  refine ⟨by change 0 < t^32; positivity, maps_pos _, hp _ hd,hc _ hd,?_,hf⟩
  change tol t + 5*tol t ≤ 8*tol t
  linarith [tol_pos ht]

theorem sparse_reps : ∀ᶠ t : ℕ in atTop, (h t:ℝ)^2 * sparse t < 1 := by
  have hh := ((poly_rate (by decide : 4 ≠ 0) 4).pow 2).mul sparse_rate
  have he := hh.lt (Rate.const (by decide) zero_lt_one) (by linarith [log_two_strict])
  filter_upwards [he] with t ht
  simpa only [h,Nat.cast_pow] using ht

theorem angular_slack {t : ℕ} (ht : 2 ≤ t) (hc : 1 < c) (ha : 0 ≤ a) :
    cutoff a t + 5 * tol t ≤ a - sigma t/c := by
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hp : (0:ℝ) < t := by linarith
  have hs : sigma t / c ≤ sigma t :=
    div_le_self (by unfold sigma; positivity) hc.le
  have hh : 5*tol t ≤ sigma t := by
    unfold tol sigma
    field_simp
    nlinarith
  unfold cutoff
  unfold sigma at hs hh ⊢
  rw [show 4/(t:ℝ)^2 = 2*(2/(t:ℝ)^2) by ring]
  linarith [rounded_le ha t]

theorem reps_ok (hc : 1 < c) (a γ : ℝ) (ha : a = 1-1/c) :
    ∀ᶠ t in atTop, (parameters a γ t).RepParams (h t) (sigma t) c := by
  filter_upwards [sparse_reps,eventually_ge_atTop (2:ℕ)] with t hs ht
  have hp : 0 < t := by omega
  refine ⟨by unfold h; positivity,(tol_pos hp).le,by unfold sigma; positivity,
    ?_,hs,hc,?_⟩
  · change 1 + (h t:ℝ)*tol t ≤ (h t:ℝ)*(sigma t)^2
    unfold h tol sigma
    rw [Nat.cast_pow]
    field_simp
    norm_num
  · have h₀ : 0 ≤ a := by rw [ha]; exact sub_nonneg.mpr (div_le_self zero_le_one hc.le)
    simpa only [ha] using angular_slack ht hc h₀

theorem slots_ok : ∀ᶠ t in atTop, 4 ≤ (slots t:ℝ)*sparse t*shrink t := by
  have hh := (slots_rate.mul sparse_rate).mul shrink_rate
  have he := (Rate.const (by decide) (by norm_num : (0:ℝ)<4)).lt hh
    (by linarith [log_two_strict])
  filter_upwards [he] with t ht using ht.le

/-- All numerical conditions for all the local constructions hold
uniformly in the allowed dimension range. -/
theorem admissible (hc : 1 < c) (ha : a = 1-1/c) (hg : Target a γ) :
    ∀ᶠ t in atTop, ∀ D ≤ high t,
      (parameters a γ t).TreeParams D 1 (slots t) (h t) (sigma t) c := by
  filter_upwards [level_ok hg,reps_ok hc a γ ha,slots_ok,
    tol_lim.eventually_lt_const zero_lt_one,eventually_gt_atTop (0:ℕ)]
    with t hl hr hs ht hp
  intro D hd
  refine ⟨hl _ hd,hr,by unfold slots; positivity,ht.le,shrink_lt hp,?_,hs⟩
  change 0 ≤ sparse t
  unfold sparse
  positivity

end DetANN.Sizes
