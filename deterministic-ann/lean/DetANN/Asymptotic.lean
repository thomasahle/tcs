import DetANN.InputScale
import DetANN.Curve

/-!
For every fixed polylogarithmic bound on the dimension, all sufficiently
large input sizes admit one tree for all queries and all radii. The
preprocessing population, storage and traversal bounds allow any fixed
polynomial in the explicitly counted local sizes. The statements concern
mathematical records and
tests, not the execution of a bit machine.
-/
noncomputable section
open Real Filter Topology
namespace DetANN.Sizes

abbrev Stored (a γ : ℝ) (t n D : ℕ) :=
  (parameters a γ t).Tree (slots t) 1 (Fin D) (Fin n)

variable {a γ c u q η : ℝ} {t n D k : ℕ}

/-- The tree certificate independent of any asymptotic error allowance. -/
def Certified (P : Fin n → Fin D → Bool) (c : ℝ) (T : Stored a γ t n D) :=
  Scale.HammingIndex P c (h t) (depth n (shrink t)) (radDepth t) T

/-- An upper bound for the counters after multiplying by an arbitrary
fixed polynomial in the local sizes. -/
structure Cost (P : Fin n → Fin D → Bool) (u q η : ℝ) (k : ℕ)
    (T : Stored a γ t n D) : Prop where
  preprocessing : ∃ w, Scale.Tree.Assembled (fun i => embed (P i)) (h t) Finset.univ T w ∧
    (↑(localSize a γ t ^ k * w:ℕ):ℝ) ≤ (n:ℝ)^(1+u+η)
  storage : (↑(localSize a γ t ^ k * T.records:ℕ):ℝ) ≤ (n:ℝ)^(1+u+η)
  query (y : Fin D → Bool) :
    (↑(localSize a γ t ^ k * T.work (embed y):ℕ):ℝ) ≤ (n:ℝ)^(q+η)

theorem certified_at_scale (hc : 1 < c) (ha : a = 1-1/c) (hg : Target a γ) :
    ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, 0 < n → (t:ℝ)^100 ≤ log n →
      ∀ D ≤ high t, ∀ P : Fin n → Fin D → Bool, ∃ T : Stored a γ t n D,
        Certified P c T := by
  filter_upwards [admissible hc ha hg,eventually_gt_atTop (0:ℕ)] with t hs ht
  intro n hn _ D hd P
  exact Scale.hamming_tree P hn (hs D hd) _ _
    (depth_ok n (shrink_pos t) (shrink_lt ht)) (rad_depth_ok ht hd)

theorem storage_power {L W X : ℕ} {u u' : ℝ} (hn : 0 < n) (hu : u' ≤ u)
    (hx : X ≤ n*W)
    (hb : (↑(L*W:ℕ):ℝ) ≤ (n:ℝ)^(u'+η)) :
    (↑(L*X:ℕ):ℝ) ≤ (n:ℝ)^(1+u+η) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [add_assoc, rpow_add hp, rpow_one]
  apply le_trans (Nat.cast_le.mpr (Nat.mul_le_mul_left L hx))
  rw [mul_left_comm L n W, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (hb.trans (rpow_le_rpow_of_exponent_le hn'
    (add_le_add_left hu _))) hp.le

theorem cost_at_scale (hg : Target a γ) (hu : updateExp a γ ≤ u)
    (hq : queryExp a γ ≤ q) (hη : 0 < η) (k : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, 0 < n → (t:ℝ)^100 ≤ log n →
      ∀ D ≤ high t, ∀ (P : Fin n → Fin D → Bool) (c : ℝ) (T : Stored a γ t n D),
        Certified P c T → Cost P u q η k T := by
  filter_upwards [scaled_cost hg k (update_rate hg) hη,
    scaled_cost hg k (query_rate hg) hη] with t hs hv
  intro n hn hsize D hd P c T hT
  constructor
  · obtain ⟨w,trace,hw⟩ := hT.construction
    exact ⟨w,trace,storage_power hn hu hw (hs n hn hsize D hd)⟩
  · exact storage_power hn hu hT.storage (hs n hn hsize D hd)
  · intro y
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    exact (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (hT.visits y))).trans
      ((hv n hn hsize D hd).trans
        (rpow_le_rpow_of_exponent_le hn' (add_le_add_left hq η)))

theorem Certified.nearest {P : Fin n → Fin D → Bool} {T : Stored a γ t n D}
    (hT : Certified P c T) (y : Fin D → Bool) :
    ∃ i ∈ T.probe (embed y), T.answer P y = some i ∧
      ∀ j, (hamming (P i) y:ℝ) ≤ c * hamming (P j) y := hT.correct y

theorem Certified.promised {P : Fin n → Fin D → Bool} {T : Stored a γ t n D}
    (hT : Certified P c T) (hc : 1 < c) (y : Fin D → Bool) (r : ℝ)
    (hne : ∃ i, (hamming (P i) y:ℝ) ≤ r) :
    ∃ j, T.answer P y = some j ∧ (hamming (P j) y:ℝ) ≤ c*r :=
  Scale.HammingIndex.promised hT (by linarith) y r hne

/-- The polylogarithmic-dimension ALRW bound for the sum of input
populations, stored records, and query tests. There are no assumptions
about the data, numerical cap parameters or projection quality.
k = 0 gives the raw counts. -/
theorem hamming_alrw (hc : 1 < c) (hu : 0 ≤ u) (hq : 0 ≤ q)
    (hb : √(2*c-1) ≤ c*√q + (c-1)*√u) (d k : ℕ) (hη : 0 < η) :
    let a := 1-1/c
    let γ := ratio a u
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, (D:ℝ) ≤ (log n)^d →
      ∀ P : Fin n → Fin D → Bool, ∃ T : Stored a γ (scale n) n D,
        Certified P c T ∧ Cost P u q η k T := by
  intro a γ
  have ha : a = 1-1/c := rfl
  obtain ⟨hp,hl⟩ := angle_range hc ha
  have hg : Target a γ := ratio_ok hp hl
  have hu' : updateExp a γ ≤ u := data_fit hp hl hu
  have hq' : queryExp a γ ≤ q := query_fit hc ha hu hq hb
  filter_upwards [scale_top.eventually (certified_at_scale hc ha hg),
    scale_top.eventually (cost_at_scale hg hu' hq' hη k),
    scale_dimension d, eventually_gt_atTop (0:ℕ)] with n hs hk hd hn
  intro D hD P
  have hdim : D ≤ high (scale n) := by exact_mod_cast hD.trans hd
  obtain ⟨T,hT⟩ := hs n hn (scale_lower hn) D hdim P
  exact ⟨T,hT,hk n hn (scale_lower hn) D hdim P c T hT⟩

end DetANN.Sizes
