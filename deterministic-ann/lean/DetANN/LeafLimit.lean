import DetANN.Margin

/-!
Interface between the two scales. Choose N = 2^(t/192) rounded down
in the exponent. Then N^192 fits in the range of the leaf theorem.
The same input mesh is used for every dimension and radius.
-/
open Real Filter Topology DetANN.Sizes DetANN.Rational
namespace DetANN.Blocks

variable {n t p k : ℕ} {a γ c u q η : ℝ}

structure Window (n p k : ℕ) (c : ℝ) : Prop extends Base n p c where
  large : 13 ≤ p
  coefficient : c+2 ≤ k
  room : 32*k*(scale n)^2 ≤ size p

theorem Window.pos (h : Window n p k c) : 0 < k := by
  have hc := h.valid.trans_le (reduced_le _ _)
  have he : (0:ℝ) < k := by linarith [h.coefficient]
  exact_mod_cast he

theorem Window.small (h : Window n p k c) : k ≤ size p :=
  (show k ≤ 32*k by omega).trans
    ((Nat.le_mul_of_pos_right _ (pow_pos (show 0 < scale n by have := h.scale_ok; omega) 2)).trans
      h.room)

theorem power_rate : Rate 1 (fun t => (size (power t):ℝ)) ((1/192)*log 2) := by
  simp only [size,Nat.cast_pow,Nat.cast_ofNat]
  apply Rate.power (by decide) (by norm_num)
  have h := (tendsto_const_nhds (x := (1:ℝ))).div_atTop cast_top
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun t : ℕ => (1/192:ℝ) - 1/t) atTop (𝓝 (1/192:ℝ)) by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1/192:ℝ))).sub h)
    tendsto_const_nhds
  all_goals
    filter_upwards [eventually_gt_atTop (0:ℕ)] with t ht
    have h₁ : (192:ℝ)*power t ≤ t := by exact_mod_cast (Nat.mul_div_le t 192)
    have h₂ : (t:ℝ) < 192*((power t:ℝ)+1) := by
      exact_mod_cast (show t < 192*(power t+1) by unfold power; omega)
    rw [pow_one]
    field_simp
    linarith

theorem dominates (b : ℝ) (hb : 0 < b) (j : ℕ) :
    ∀ᶠ t : ℕ in atTop, b*((t:ℝ)+1)^j ≤ size (power t) := by
  have h := (Rate.const (by decide : 1 ≠ 0) hb).mul
    (((Rate.id (by decide)).add (Rate.const (by decide) zero_lt_one)).pow j)
  exact (h.lt power_rate (by simp; linarith [log_two_strict])).mono fun _ he => he.le

theorem eventual_window (hc : 1 < c) (hk : c+2 ≤ k) :
    ∀ᶠ n : ℕ in atTop, Window n (power (scale n)) k c := by
  have hc' : 0 < c := by linarith
  have hk' : (0:ℝ) < k := by linarith
  have h := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (pow_top (by decide : 2 ≠ 0))).eventually_lt_const (show 0 < c-1 by linarith)
  filter_upwards [scale_top.eventually (dominates 4 (by norm_num) 100),
    scale_top.eventually (dominates (32*k) (by positivity) 2),
    scale_top.eventually h, scale_top.eventually (eventually_ge_atTop (2496:ℕ)),
    eventually_gt_atTop (0:ℕ)] with n h₁ h₂ h₃ ht hn
  have hl : 13 ≤ power (scale n) := by unfold power; omega
  have hh : 32*(k:ℝ)*(scale n:ℝ)^2 ≤ size (power (scale n)) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (le_add_of_nonneg_right zero_le_one) _) (by positivity)).trans h₂
  have hs : 1 ≤ (scale n:ℝ) := by exact_mod_cast (show 1 ≤ scale n by omega)
  have hm : log n ≤ log ((2:ℝ)^size (power (scale n))) := by
    rw [log_pow]
    linarith [scale_upper hn,mul_le_mul_of_nonneg_left log_two_strict.le
      (Nat.cast_nonneg (α := ℝ) (size (power (scale n))))]
  have hn' := (log_le_log_iff (by positivity) (by positivity)).mp hm
  refine ⟨⟨hn,by exact_mod_cast hn',by omega,by omega,?_,?_⟩,hl,hk,by exact_mod_cast hh⟩
  · unfold reduced
    linarith
  · linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hs)
      (show 0 ≤ 32*(k:ℝ) by positivity)]

theorem eventual_leaves (hc : 1 < c) (hu : 0 ≤ u) (hq : 0 ≤ q)
    (hb : √(2*c-1) ≤ c*√q + (c-1)*√u) (hη : 0 < η) :
    let a := 1-1/c
    let γ := ratio a u
    ∀ᶠ n : ℕ in atTop, Base n (power (scale n)) c →
      Leaves n (power (scale n)) (mesh a (scale n)) (mesh γ (scale n))
        (reduced c (scale n)) ((n:ℝ)^(1+u+η)) ((n:ℝ)^(q+η)) := by
  intro a γ
  have ha : a = 1-1/c := rfl
  obtain ⟨hp,hl⟩ := angle_range hc ha
  have hg : Target a γ := ratio_ok hp hl
  have hu' : updateExp a γ ≤ u := data_fit hp hl hu
  have hq' : queryExp a γ ≤ q := query_fit hc ha hu hq hb
  filter_upwards [scale_top.eventually (eventual_ready hg),
    scale_top.eventually (cost_at_scale hg hu' hq' hη (0+10))] with n hs hk
  intro h
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast h.pop
  have ht := h.scale_ok
  refine ⟨h.pop,h.max,h.level,by linarith [h.valid],(reduced_le _ _).trans h.bounded,
    ?_,one_le_rpow hn (by linarith),?_⟩
  · simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hn
      (show 1 ≤ 1+u+η by linarith)
  intro s hd P
  have hdim : 2^s ≤ high (scale n) :=
    Nat.pow_le_pow_right (by decide) (hd.trans (Nat.mul_div_le _ _))
  have hg' := hs _ hdim
  obtain ⟨T,hT,he⟩ := assemble_spec P h.pop hc ha hg'
  have hi := efficient_box (compiled (by omega) hdim hT
    (hk n h.pop (scale_lower h.pop) _ hdim P c T hT))
  erw [he] at hi
  obtain ⟨_,w,_,_,_,hw⟩ := hi.construction
  refine ⟨reduced_correct P h.pop ht h.valid ha γ,?_,fun y => ?_⟩
  · rw [pow_zero,one_mul] at hw
    exact le_trans (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.le_add_left _ _) _)) hw
  · simpa only [pow_zero,one_mul] using hi.query y

end DetANN.Blocks
