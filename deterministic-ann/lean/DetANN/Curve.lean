import DetANN.Parameters

/-!
Select a frontier point below any admissible pair of exponent budgets.
The explicit rule clips only at the zero-query endpoint.
-/
noncomputable section
open Real
namespace DetANN.Sizes

def ratio (a u : ℝ) := min (a + √u * √(1-a^2)) (1/a)

theorem angle_range {c a : ℝ} (hc : 1 < c) (ha : a = 1 - 1/c) :
    0 < a ∧ a < 1 := by
  have hc' : 0 < c := by linarith
  rw [ha]
  constructor
  · rw [sub_pos, div_lt_iff₀ hc', one_mul]
    exact hc
  · exact sub_lt_self _ (by positivity)

theorem ratio_ok {a u : ℝ} (hp : 0 < a) (hlt : a < 1) : Target a (ratio a u) := by
  refine ⟨hp,hlt,?_,?_⟩
  · exact le_min (le_add_of_nonneg_right (by positivity))
      ((le_div_iff₀ hp).mpr (by nlinarith))
  · have hh : ratio a u ≤ 1/a := min_le_right _ _
    rwa [le_div_iff₀ hp, mul_comm] at hh

theorem data_fit {a u : ℝ} (hp : 0 < a) (hlt : a < 1) (hu : 0 ≤ u) :
    updateExp a (ratio a u) ≤ u := by
  have h := ratio_ok (u := u) hp hlt
  rw [update_sq h.denom, div_le_iff₀ h.denom]
  have hv : ratio a u - a ≤ √u * √(1-a^2) := by
    exact sub_le_iff_le_add'.mpr (min_le_left _ _)
  have he := pow_le_pow_left₀ (sub_nonneg.mpr h.lo) hv 2
  rwa [mul_pow,sq_sqrt hu,sq_sqrt h.denom.le] at he

theorem query_fit {a c u q : ℝ} (hc : 1 < c) (ha : a = 1-1/c) (hu : 0 ≤ u)
    (hq : 0 ≤ q) (hb : √(2*c-1) ≤ c*√q + (c-1)*√u) :
    queryExp a (ratio a u) ≤ q := by
  obtain ⟨hp,hlt⟩ := angle_range hc ha
  have h := ratio_ok (u := u) hp hlt
  rcases le_total (a + √u * √(1-a^2)) (1/a) with he | he
  · have hf : updateExp a (ratio a u) = u := by
      rw [update_sq h.denom, ratio, min_eq_left he, add_sub_cancel_left, mul_pow, sq_sqrt hu,
        sq_sqrt h.denom.le, mul_div_cancel_right₀ _ h.denom.ne']
    have hv := alrw hc ha h.lo h.hi
    rw [hf] at hv
    have hh : √(queryExp a (ratio a u)) ≤ √q := by
      apply le_of_mul_le_mul_left _ (show 0 < c by linarith)
      linarith
    have hx := pow_le_pow_left₀ (sqrt_nonneg _) hh 2
    rwa [sq_sqrt h.query, sq_sqrt hq] at hx
  · rw [query_sq h.denom,ratio,min_eq_right he,mul_one_div,div_self hp.ne',sub_self]
    simpa

end DetANN.Sizes
