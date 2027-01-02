import DetANN.Grid

/-!
A short list of directions with small vector sum. If checking their original
points gives no acceptable answer, a near point must have high correlation
with the query direction about the same centre.
-/
noncomputable section
open Real Finset
open scoped Classical
namespace DetANN

variable {ι X : Type*} [Fintype ι] [Fintype X]

omit [Fintype X] in
theorem clean_representatives {z : X → Vec ι}
    (hz : ∀ i, sqn (z i) = 1) {τ σ : ℝ} (hτ : 0 ≤ τ) {l : ℕ} (hl : 0 < l)
    (hσ : 0 ≤ σ) (hsize : 1 + l*τ ≤ l*σ^2)
    {t : Fin l → X} (ht : clean (corr z τ) t) :
    ∀ w : Vec ι, sqn w = 1 → ∃ j, -σ ≤ ip (z (t j)) w := by
  haveI : Nonempty (Fin l) := ⟨⟨0,hl⟩⟩
  intro w hw
  have hsum : sqn (∑ j, z (t j)) ≤ ((l:ℝ)*σ)^2 := by
    have hh := clean_sum z (fun i => (hz i).le) hτ t ht
    rw [Fintype.card_fin] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left hsize (by positivity)).trans_eq (by ring))
  have hc := ip_sq_le (∑ j, z (t j)) w
  rw [ip_sum_left, hw, mul_one] at hc
  by_contra! h
  have hh : ∑ j, ip (z (t j)) w < (l:ℝ) * -σ := by
    simpa using sum_lt_sum_of_nonempty univ_nonempty (fun j _ => h j)
  nlinarith [hc.trans hsum, mul_nonneg (Nat.cast_nonneg (α := ℝ) l) hσ]

theorem representatives [Nonempty X] {z : X → Vec ι}
    (hz : ∀ i, sqn (z i) = 1) {τ σ : ℝ} (hτ : 0 ≤ τ) {l : ℕ} (hl : 0 < l)
    (hσ : 0 ≤ σ) (hsize : 1 + l*τ ≤ l*σ^2)
    (hpair : (l:ℝ)^2 * pairs (corr z τ) < 1) :
    ∃ t : Fin l → X, clean (corr z τ) t ∧
      ∀ w : Vec ι, sqn w = 1 → ∃ j, -σ ≤ ip (z (t j)) w := by
  haveI : Nonempty (Fin l) := ⟨⟨0,hl⟩⟩
  have hp : 0 < mass (clean (K := Fin l) (corr z τ)) := by
    apply lt_of_lt_of_le _ (clean_fraction _)
    rw [Fintype.card_fin]
    linarith
  obtain ⟨t,ht⟩ := Classical.choice (nonempty_of_mass_pos hp)
  exact ⟨t,ht,clean_representatives hz hτ hl hσ hsize ht⟩

omit [Fintype ι] in
theorem delta_sub (x y p : Vec ι) : x - y = (x-p) - (y-p) := by
  funext i
  simp only [Pi.sub_apply]
  ring

theorem distance_angle {x q p : Vec ι} {R Q : ℝ}
    (hR : 0 < R) (hQ : 0 < Q) (hx : sqn (x-p) = R^2) (hq : sqn (q-p) = Q^2) :
    sqn (x-q) = R^2 + Q^2 - 2*R*Q*ip (unit (x-p)) (unit (q-p)) := by
  rw [delta_sub x q p, sqn_sub, ip_unit, hx, hq, sqrt_sq hR.le, sqrt_sq hQ.le]
  field_simp
  ring

theorem unresolved_angle {R Q c r σ d e : ℝ} (hR : 0 < R) (hQ : 0 < Q)
    (hc : 1 < c) (hne : R^2+Q^2-2*R*Q*d ≤ r)
    (hfar : c*r < R^2+Q^2-2*R*Q*e) (he : -σ ≤ e) :
    1-1/c-σ/c < d := by
  have hc0 : 0 < c := by linarith
  have hsep := mul_le_mul_of_nonneg_left hne hc0.le
  have ht := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*R*Q by positivity)
  have hh := mul_nonneg (sub_nonneg.mpr hc.le) (sq_nonneg (R-Q))
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ c by linarith)
  rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hc0.ne', mul_div_cancel₀ _ hc0.ne']
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*R*Q by positivity)
  linarith

omit [Fintype X] in
theorem representative_test {x : X → Vec ι} {p q : Vec ι} {S c r σ : ℝ}
    (hS : 0 < S) (hx : ∀ i, sqn (x i - p) = S)
    {l : ℕ} (hl : 0 < l) (t : Fin l → X)
    (ht : ∀ w : Vec ι, sqn w = 1 → ∃ j, -σ ≤ ip (unit (x (t j)-p)) w)
    (hc : 1 < c) (a : X) (hne : sqn (x a-q) ≤ r)
    (hbad : ∀ j, c*r < sqn (x (t j)-q)) :
    0 < sqn (q-p) ∧ 1-1/c-σ/c < ip (unit (x a-p)) (unit (q-p)) := by
  have hQ : 0 < sqn (q-p) := by
    apply sqn_pos
    intro he
    have heq : q = p := sub_eq_zero.mp he
    subst q
    rw [hx] at hne
    have h := hbad ⟨0,hl⟩
    rw [hx] at h
    nlinarith
  obtain ⟨j,hj⟩ := ht (unit (q-p)) (sqn_unit hQ)
  have h₁ := sqrt_pos_of_pos hS
  have h₂ := sqrt_pos_of_pos hQ
  have hd (i : X) := distance_angle h₁ h₂ ((hx i).trans (sq_sqrt hS.le).symm)
    (sq_sqrt hQ.le).symm
  have hfar := hbad j
  rw [hd] at hfar hne
  exact ⟨hQ, unresolved_angle h₁ h₂ hc hne hfar hj⟩

namespace Scale

/-- Sufficient inequalities for checking representatives before the filter step. -/
structure RepParams (s : Scale) (l : ℕ) (σ c : ℝ) : Prop where
  count : 0 < l
  nonneg : 0 ≤ s.τ
  pos : 0 ≤ σ
  size : 1 + l*s.τ ≤ l*σ^2
  sparse : (l:ℝ)^2 * s.sparse < 1
  approx : 1 < c
  slack : s.a + 5*s.δ ≤ 1 - 1/c - σ/c

theorem cover_remainder (s : Scale) {U l : ℕ} {S σ c : ℝ} (p : Vec ι) (x : X → Vec ι)
    (hr : s.RepParams l σ c) (hS : 0 < S) (hx : ∀ i, sqn (x i-p) = S)
    {f : s.Plan ι} {t : Fin l → X}
    (hf : s.Level (directions U p) (fun i => unit (x i-p)) f)
    (ht : clean (corr (fun i => unit (x i-p)) s.τ) t) :
    ∀ q : Vec ι, OnGrid U q → ∀ (r : ℝ) (a : X), sqn (x a-q) ≤ r →
      (∃ j, sqn (x (t j)-q) ≤ c*r) ∨ ∃ i,
        s.update f (fun i => unit (x i-p)) a i ∧
        s.query f (fun i => unit (x i-p)) (unit (q-p)) i := by
  have hsum := clean_representatives
    (fun i => sqn_unit (hS.trans_eq (hx i).symm)) hr.nonneg hr.count hr.pos hr.size ht
  intro q hq r a hne
  by_cases he : ∃ j, sqn (x (t j)-q) ≤ c*r
  · exact Or.inl he
  push Not at he
  obtain ⟨hQ,hangle⟩ := representative_test hS hx hr.count t hsum hr.approx a hne he
  exact Or.inr (hf.cover a (unit (q-p)) ⟨q,hq,rfl⟩ (sqn_unit hQ)
    (hr.slack.trans hangle.le))

/-- One complete sparse part of a node, on the original integer grid.
This statement quantifies over all squared near thresholds simultaneously. -/
theorem sphere_level (s : Scale) [DecidableEq ι] [Nonempty X]
    {U l : ℕ} {S σ c : ℝ} (p : Vec ι) (x : X → Vec ι)
    (hs : s.Valid (Fintype.card ι) ((2*(Fintype.card ι*U)+1)^s.b))
    (hr : s.RepParams l σ c) (hg : ∀ i, OnGrid U (x i))
    (hS : 0 < S) (hx : ∀ i, sqn (x i-p) = S)
    (hp : pairs (corr (fun i => unit (x i-p)) s.τ) ≤ s.sparse) :
    let z := fun i => unit (x i-p)
    ∃ (f : s.Plan ι) (t : Fin l → X),
      s.Built z (s.gridBook U p) f ∧ s.Level (directions U p) z f ∧
      clean (corr z s.τ) t ∧
      ∀ q : Vec ι, OnGrid U q → ∀ (r : ℝ) (a : X), sqn (x a-q) ≤ r →
        (∃ j, sqn (x (t j)-q) ≤ c*r) ∨
        ∃ i, s.update f z a i ∧ s.query f z (unit (q-p)) i := by
  intro z
  have hpos (i : X) : 0 < sqn (x i-p) := hS.trans_eq (hx i).symm
  have hz (i : X) : sqn (z i) = 1 := sqn_unit (hpos i)
  obtain ⟨f,hb,hf⟩ := s.grid_level p x hs hg hpos hp
  obtain ⟨t,ht,_⟩ := representatives hz hr.nonneg hr.count hr.pos hr.size
    ((mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans_lt hr.sparse)
  exact ⟨f,t,hb,hf,ht,s.cover_remainder p x hr hS hx hf ht⟩

end Scale
end DetANN
