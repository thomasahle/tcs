import DetANN.Guard

/-!
The rational guard implies every geometric condition, and it passes
eventually throughout the allowed range of input dimensions.
-/
noncomputable section
open Real Filter Topology DetANN.Sizes
namespace DetANN.Rational

variable {a γ c : ℝ} {D t : ℕ}

theorem eventual_ready (hg : Target a γ) :
    ∀ᶠ t : ℕ in atTop, ∀ D ≤ high t, ready (mesh a t) (mesh γ t) t D = true := by
  filter_upwards [eventually_ge_atTop (2:ℕ),cutoff_target hg,
    (budget_lim hg).eventually_lt_const (show energy a γ < energy a γ+1 by linarith),
    cast_top.eventually (eventually_gt_atTop (9*(energy a γ + 11))),dictionary_room,
    projection_ok,few_ok,sparse_reps,slots_ok] with t ht hc hL hh hd hp hf hs hb
  intro D hD
  exact (ready_spec _ _ _ _).mpr ⟨ht,hD,hc,by linarith,hd _ hD,hp _ hD,hf,hs,hb⟩

theorem reach_guard (ht : 0 < t) (hc : Target (cutoff a t) (rounded γ t))
    (hL : logBudget a γ t / (t:ℝ)^4 + 10 ≤ (t:ℝ)/9) :
    0 < reach a γ t ∧
    (threshold t + gap (rounded γ t))^2 * energy (cutoff a t) (rounded γ t)
      ≤ reach a γ t ^ 2 ∧ reach a γ t ^ 4 ≤ 4 * (↑(t^64:ℕ):ℝ) := by
  have he : 0 < energy (cutoff a t) (rounded γ t) := zero_lt_one.trans_le hc.energy
  have hg : 0 < gap (rounded γ t) := by linarith [(gap_ok hc).1]
  have hu : 0 ≤ threshold t := by unfold threshold; positivity
  have hp : 0 < reach a γ t := by unfold reach; positivity
  refine ⟨hp,by rw [reach,mul_pow,sq_sqrt he.le],?_⟩
  have h₀ : logBudget a γ t / (t:ℝ)^4 ≤ (t:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) t]
  have h₁ := (div_le_iff₀ (by positivity)).mp h₀
  have h₂ : reach a γ t ^ 2 ≤ 2*(t:ℝ)^5 := by linarith [round_budget hc]
  rw [show 4 = 2*2 from rfl, pow_mul, Nat.cast_pow]
  apply le_trans (pow_le_pow_left₀ (sq_nonneg _) h₂ 2)
  rw [mul_pow,← pow_mul,show (2:ℝ)^2 = 4 by norm_num]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast ht) (by decide)) (by norm_num)

theorem deletion_guard (ht : 0 < t) (hc : Target (cutoff a t) (rounded γ t))
    (hL : logBudget a γ t / (t:ℝ)^4 + 10 ≤ (t:ℝ)/9) :
    success a γ t ≤ lowerHit (reach a γ t) - discarded t := by
  have hp := success_pos a γ t
  have he : discarded t ≤ success a γ t := by
    rw [← log_le_log_iff (discarded_pos t) hp,
      ← div_le_div_iff_of_pos_right (by positivity : 0 < (t:ℝ)^4)]
    apply le_trans (discarded_le ht)
    rw [success,lowerHit,log_div (by positivity) (by positivity),log_exp]
    have h₁ : log 2 / (t:ℝ)^4 ≤ 1 :=
      (div_le_self (by linarith [log_two_strict] : 0 ≤ log 2)
        (one_le_pow₀ (by exact_mod_cast ht))).trans
          (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
    have h₂ := div_le_div_of_nonneg_right (round_budget hc)
      (by positivity : 0 ≤ (t:ℝ)^4)
    simp only [add_div,sub_div,neg_div] at h₂ ⊢
    linarith
  unfold success at *
  linarith

theorem guarded (hc : 1 < c) (ha : a = 1-1/c)
    (hpass : ready (mesh a t) (mesh γ t) t D = true) :
    2 ≤ t ∧ D ≤ high t ∧
    (parameters a γ t).TreeParams D 1 (Sizes.slots t) (h t) (sigma t) c := by
  obtain ⟨ht,hd,hg,hL,hb,hp,hf,hs,hB⟩ := (ready_spec _ _ _ _).mp hpass
  have ht' : 0 < t := by omega
  have hm := gap_ok hg
  obtain ⟨hpos,he,hr⟩ := reach_guard ht' hg hL
  obtain ⟨ht₁,ht₂,ht₃⟩ := table_budgets hg ht'
  refine ⟨ht,hd,⟨?_,?_,by unfold Sizes.slots; positivity,tol_le_one ht',shrink_lt ht',?_,hB⟩⟩
  · refine ⟨by change 0 < t^32; positivity, maps_pos _, hp,?_,?_,hf⟩
    · exact ⟨by change 0 < t^64; positivity,by change 0 < t^2; positivity,
        by change 0 < threshold t; unfold threshold; positivity,
        hg.pos.le,hg.lt,hg.lo,hg.hi,mul_nonneg (by norm_num) (tol_pos ht').le,shrink_pos _,
        hm.1,hm.2,hpos,he,hr,deletion_guard ht' hg hL,dictionary_log hb,
        by change 1 ≤ (maps t:ℝ); exact_mod_cast maps_pos t,ht₁,ht₂,ht₃⟩
    · change tol t + 5*tol t ≤ 8*tol t
      linarith [tol_pos ht']
  · refine ⟨by unfold h; positivity,(tol_pos ht').le,by unfold sigma; positivity,
      ?_,hs,hc,?_⟩
    · change 1 + (h t:ℝ)*tol t ≤ (h t:ℝ)*(sigma t)^2
      unfold h tol sigma
      rw [Nat.cast_pow]
      field_simp
      norm_num
    · simpa only [ha] using angular_slack ht hc (angle_range hc ha).1.le
  · change 0 ≤ sparse t
    unfold sparse
    positivity

end DetANN.Rational
