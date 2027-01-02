import DetANN.Asymptotic
import DetANN.Charges

/-!
The polylogarithmic-dimension theorem with a discrete stored index
and computable query. Count the input data, compiled table cells,
node populations and traversal loops. Construction uses mathematical
finite choices. The query accepts only bits, arrays and indices.
-/
noncomputable section
open Real Filter Topology
namespace DetANN.Sizes

variable {a γ c u q η : ℝ} {D t n k : ℕ}

theorem charge_small (a γ : ℝ) (hd : D ≤ high t) :
    1 + (D+1) + Lookup.localCharge D (slots t) (b t) (maps t) (draws a γ t)
      ≤ localSize a γ t ^ 10 := by
  have he : base t ≤ base t ^ order t := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < base t from by
      unfold base; omega) (show 1 ≤ order t from by unfold order; omega)
  have hl : base t ^ order t ≤ localSize a γ t := by unfold localSize; generalize 2^(b t*t^64) = z; omega
  have hz : base t ≤ localSize a γ t := he.trans hl
  have hp : 0 < high t := by unfold high; positivity
  apply Lookup.localCharge_le
  · unfold base at hz; omega
  · unfold base at hz; omega
  · unfold localSize; generalize 2^(b t*t^64) = z; omega
  · unfold base at hz; omega
  · unfold localSize; generalize 2^(b t*t^64) = z; omega
  · unfold localSize; generalize 2^(b t*t^64) = z; omega
  · apply le_trans _ hl
    have hh : Lookup.radix D ≤ base t := by
      simp only [Lookup.radix,Fintype.card_fin,mul_one,base]
      omega
    exact (Nat.pow_le_pow_left hh _).trans (Nat.pow_le_pow_right (by unfold base; omega)
      (by unfold order; omega))

theorem stored_cost {r w m l Z : ℕ} {R : ℝ} (hn : n ≤ w)
    (hZ : 1 + (D+1) + l ≤ Z ^ 10) (hm : m ≤ l*r)
    (hw : (↑(Z^(k+10)*w : ℕ):ℝ) ≤ R) (hr : (↑(Z^(k+10)*r : ℕ):ℝ) ≤ R) :
    (↑(Z^k*(w + n*(D+1) + m) : ℕ):ℝ) ≤ R := by
  have h : (↑(Z^(k+10)*max w r : ℕ):ℝ) ≤ R := by
    rcases le_total w r with hh|hh
    · rwa [max_eq_right hh]
    · rwa [max_eq_left hh]
  apply le_trans _ h
  rw [Nat.cast_le,pow_add,mul_assoc]
  apply Nat.mul_le_mul_left
  apply le_trans _ (Nat.mul_le_mul_right _ hZ)
  rw [add_mul,add_mul,one_mul,mul_comm n]
  exact Nat.add_le_add (Nat.add_le_add (le_max_left _ _)
    (Nat.mul_le_mul_left _ (hn.trans (le_max_left _ _))))
    (hm.trans (Nat.mul_le_mul_left _ (le_max_right _ _)))

abbrev Index (a γ : ℝ) (t n D : ℕ) :=
  Lookup.Packed D (b t) (maps t) (draws a γ t) (Fin n)

/-- The witness T describes preprocessing and can be discarded. Only
the packed index I and the original data P are used by the query. -/
structure Indexed (P : Fin n → Fin D → Bool) (c u q η : ℝ) (k : ℕ)
    (I : Index a γ t n D) : Prop where
  construction : ∃ T : Stored a γ t n D, ∃ w, T.pack = I ∧ Certified P c T ∧
    Scale.Tree.Assembled (fun i => embed (P i)) (h t) Finset.univ T w ∧
    (↑(localSize a γ t ^ k * (w + n*(D+1) + I.cells):ℕ):ℝ) ≤ (n:ℝ)^(1+u+η)
  query (y : Fin D → Bool) :
    (↑(localSize a γ t ^ k * I.ticks y:ℕ):ℝ) ≤ (n:ℝ)^(q+η)
  nearest (y : Fin D → Bool) :
    ∃ i, I.answer P y = some i ∧ ∀ j, (hamming (P i) y:ℝ) ≤ c*hamming (P j) y

theorem Indexed.promised {P : Fin n → Fin D → Bool} {I : Index a γ t n D}
    (hi : Indexed P c u q η k I) (hc : 1 < c) (y : Fin D → Bool) (r : ℝ)
    (hne : ∃ i, (hamming (P i) y:ℝ) ≤ r) :
    ∃ j, I.answer P y = some j ∧ (hamming (P j) y:ℝ) ≤ c*r := by
  obtain ⟨i,hi'⟩ := hne
  obtain ⟨j,hj,h⟩ := hi.nearest y
  exact ⟨j,hj,(h i).trans (mul_le_mul_of_nonneg_left hi' (by linarith))⟩

theorem compiled {P : Fin n → Fin D → Bool} {T : Stored a γ t n D}
    (ht : 0 < t) (hd : D ≤ high t) (hT : Certified P c T)
    (hk : Cost P u q η (k+10) T) : Indexed P c u q η k T.pack := by
  have hb : 0 < (parameters a γ t).b := by change 0 < t^32; positivity
  have hz := charge_small a γ hd
  constructor
  · obtain ⟨w,ha,hw⟩ := hk.preprocessing
    have hn : n ≤ w := by simpa using Scale.Tree.population_le ha
    exact ⟨T,w,rfl,hT,ha,stored_cost hn hz T.cells_pack hw hk.storage⟩
  · intro y
    apply le_trans _ (hk.query y)
    rw [Nat.cast_le,pow_add,mul_assoc]
    apply Nat.mul_le_mul_left
    exact (T.ticks_pack hb y).trans (Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans hz))
  · intro y
    obtain ⟨i,_,he,h⟩ := hT.nearest y
    exact ⟨i,(T.pack_answer hb P y).trans he,h⟩

theorem packed_alrw (hc : 1 < c) (hu : 0 ≤ u) (hq : 0 ≤ q)
    (hb : √(2*c-1) ≤ c*√q + (c-1)*√u) (d k : ℕ) (hη : 0 < η) :
    let a := 1-1/c
    let γ := ratio a u
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, (D:ℝ) ≤ (log n)^d →
      ∀ P : Fin n → Fin D → Bool, ∃ I : Index a γ (scale n) n D,
        Indexed P c u q η k I := by
  intro a γ
  filter_upwards [hamming_alrw hc hu hq hb d (k+10) hη,
    scale_top.eventually (eventually_gt_atTop (0:ℕ)), scale_dimension d] with n hh ht hd
  intro D hD P
  obtain ⟨T,hT,hk⟩ := hh D hD P
  have hdim : D ≤ high (scale n) := by exact_mod_cast hD.trans hd
  exact ⟨T.pack,compiled ht hdim hT hk⟩

end DetANN.Sizes
