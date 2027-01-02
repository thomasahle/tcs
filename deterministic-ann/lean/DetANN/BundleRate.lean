import DetANN.Bundle

/-!
Cost of visiting every radius. If D ≤ n^δ, the fixed overhead and
all calls can be charged to the exponents with an extra 5δ.
-/
noncomputable section
open Real Filter Topology DetANN.Sizes
namespace DetANN.Bundle

variable {n D : ℕ} {u q b δ η c : ℝ} {S : Index n D}

theorem one_term (hn : 1 ≤ (n:ℝ)) (hd : 1 ≤ (D:ℝ)) (hd' : (D:ℝ) ≤ (n:ℝ)^δ)
    (hδ : 0 < δ) (hs : δ ≤ 1) (hb : 0 ≤ b) {F X Y r : ℝ}
    (hf : F ≤ (n*D:ℝ)^δ * (X+(n:ℝ)^b*r)) (hx : X ≤ (n:ℝ)^b * D)
    (hr : r ≤ D) (hy : Y ≤ 4*D) :
    Y+F ≤ 6*(n:ℝ)^δ * ((n:ℝ)^δ*(n:ℝ)^δ) * (n:ℝ)^b := by
  let z := (n:ℝ)^δ
  let w := (n:ℝ)^b
  have hz : 1 ≤ z := one_le_rpow hn hδ.le
  have hw : 1 ≤ w := one_le_rpow hn hb
  have hz' : 0 ≤ z := zero_le_one.trans hz
  have hw' : 0 ≤ w := zero_le_one.trans hw
  have hz₂ := one_le_mul_of_one_le_of_one_le hz hz
  have hd₁ : (D:ℝ) ≤ n := hd'.trans ((rpow_le_rpow_of_exponent_le hn hs).trans_eq (rpow_one _))
  have hd₂ : (n*D:ℝ)^δ ≤ z*z := by
    rw [mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hd₁ hδ.le) hz'
  have hu : X+(n:ℝ)^b*r ≤ 2*w*z := by
    have hh := add_le_add hx (mul_le_mul_of_nonneg_left hr hw')
    exact hh.trans (by linarith [mul_le_mul_of_nonneg_left hd' hw'])
  have ht := hf.trans ((mul_le_mul_of_nonneg_left hu (by positivity)).trans
    (mul_le_mul_of_nonneg_right hd₂ (by positivity)))
  have he : z ≤ z*(z*z)*w :=
    (le_mul_of_one_le_right hz' hz₂).trans (le_mul_of_one_le_right (by positivity) hw)
  change Y+F ≤ 6*z*(z*z)*w
  change (D:ℝ) ≤ z at hd'
  linarith only [hy,ht,he,hd']

theorem all_terms (hn : 0 < n) (hd : 0 < D) (hd' : (D:ℝ) ≤ (n:ℝ)^δ)
    (h₆ : 6 ≤ (n:ℝ)^δ) (hs : 5*δ ≤ η)
    (f : Slot D → ℕ)
    (hf : ∀ i, (f i:ℝ) ≤ 6*(n:ℝ)^δ * ((n:ℝ)^δ*(n:ℝ)^δ) * (n:ℝ)^b) :
    (↑(∑ i, f i : ℕ):ℝ) ≤ (n:ℝ)^(b+η) := by
  rw [Nat.cast_sum]
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by positivity
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) fun i _ => hf i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,max_eq_left hd,nsmul_eq_mul]
  apply le_trans (mul_le_mul hd'
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₆ (by positivity))
        (by positivity)) (by positivity)) (by positivity) (by positivity))
  repeat rw [← rpow_add hp]
  exact rpow_le_rpow_of_exponent_le hn' (by linarith)

theorem eventually_six (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, 6 ≤ (n:ℝ)^δ := by
  filter_upwards [(tendsto_log_atTop.comp cast_top).eventually (eventually_ge_atTop
    (log 6 / δ)), eventually_gt_atTop (0:ℕ)] with n hh hn
  rw [← log_le_log_iff (by norm_num) (by positivity),log_rpow (by positivity),mul_comm]
  exact (div_le_iff₀ hδ).mp hh

structure Efficient (S : Index n D) (P : Rational.Words n D) (c u q η : ℝ) : Prop where
  correct : Correct S P c
  space : (cells S:ℝ) ≤ (n:ℝ)^(1+u+η)
  query (y : Fin D → Bool) : (ticks S y:ℝ) ≤ (n:ℝ)^(q+η)

theorem aggregate (hn : 0 < n) (hd : 0 < D) (hd' : (D:ℝ) ≤ (n:ℝ)^δ)
    (h₆ : 6 ≤ (n:ℝ)^δ) (hδ : 0 < δ) (hs : δ ≤ 1) (hm : 5*δ ≤ η)
    (hu : 0 ≤ u) (hq : 0 ≤ q) {P : Rational.Words n D}
    (hc : Correct S P c)
    (hi : ∀ i, Large.Efficient P c u q δ (i.val+1) (S i)) :
    Efficient S P c u q η := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hd₁ : (1:ℝ) ≤ D := by exact_mod_cast hd
  have hr (i : Slot D) : ((i.val+1:ℕ):ℝ) ≤ D := by
    have hh : i.val+1 ≤ D := i.isLt.trans_le (max_eq_left hd).le
    exact_mod_cast hh
  refine ⟨hc,?_,?_⟩
  · apply all_terms hn hd hd' h₆ hm (fun i => 1+(S i).cells)
    intro i
    rw [Nat.cast_add,Nat.cast_one]
    apply one_term hn' hd₁ hd' hδ hs (by linarith) (hi i).space _ (hr i) (by linarith)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa using rpow_le_rpow_of_exponent_le hn' (show 1 ≤ 1+u by linarith)
  · intro y
    apply all_terms hn hd hd' h₆ hm (fun i => 2*(D+1)+(S i).ticks y)
    intro i
    rw [Nat.cast_add]
    apply one_term hn' hd₁ hd' hδ hs hq ((hi i).query y) _ (hr i)
    · push_cast
      linarith
    · exact le_mul_of_one_le_left (by positivity) (one_le_rpow hn' hq)

end DetANN.Bundle
