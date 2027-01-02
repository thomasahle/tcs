import DetANN.Validity

/-!
One data structure for all finite inputs. The guard is decided before
the budget powers and any tree are materialized. When the hypotheses
are unavailable an exact scan supplies the guarantee. The asymptotic
theorem below concerns the result of the executable construction.
-/
open DetANN.Sizes
namespace DetANN.Rational

structure Data (n D : ℕ) where
  b : ℕ
  M : ℕ
  T : ℕ
  tree : Lookup.Packed D b M T (Fin n)

variable {n D t : ℕ}

def box {b M T : ℕ} (tree : Lookup.Packed D b M T (Fin n)) : Data n D := ⟨b,M,T,tree⟩

def scan (n D : ℕ) : Data n D :=
  ⟨0,0,0,.node (List.finRange n) .direct []⟩

def assemble (A G : ℕ) (P : Words n D) : Data n D :=
  if ready A G (scale n) D then box (algorithm A G P)
  else scan n D

/-- Rational c > 1 and rational update budget u ≥ 0 are the only
tradeoff inputs. No query or radius is needed. -/
def index (c u : ℚ) (P : Words n D) :=
  assemble (first c (scale n)) (second c u (scale n)) P

def Data.answer (I : Data n D) (P : Words n D) (y : Fin D → Bool) := I.tree.answer P y

noncomputable section
open Real Filter Topology
variable {a γ c u q η : ℝ} {k : ℕ} {P : Words n D}

def Correct (I : Data n D) (P : Words n D) (c : ℝ) :=
  ∀ y : Fin D → Bool, ∃ i, I.answer P y = some i ∧
    ∀ j, (hamming (P i) y:ℝ) ≤ c*hamming (P j) y

theorem scan_correct (P : Words n D) (hn : 0 < n) (hc : 1 < c) :
    Correct (scan n D) P c := by
  intro y
  have he : (scan n D).answer P y = (List.finRange n).argmin (Lookup.Packed.score P y) := by
    simp [Data.answer,scan,Lookup.Packed.answer,Lookup.Packed.candidates,Lookup.Packed.walk]
  rw [he]
  cases hh : (List.finRange n).argmin (Lookup.Packed.score P y) with
  | none =>
    have hm := List.mem_finRange (⟨0,hn⟩ : Fin n)
    rw [List.argmin_eq_none.mp hh] at hm
    exact (List.not_mem_nil hm).elim
  | some i =>
    have hi : i ∈ (List.finRange n).argmin (Lookup.Packed.score P y) := hh
    refine ⟨i,rfl,fun j => ?_⟩
    have hl := (Scale.Tree.score_order P y i j (List.le_of_mem_argmin (List.mem_finRange j) hi)).1
    exact (Nat.cast_le.mpr hl).trans (le_mul_of_one_le_left (by positivity) hc.le)

theorem assemble_params (P : Words n D) (hn : 0 < n) (ht : 2 ≤ scale n)
    (hd : D ≤ high (scale n))
    (hs : (parameters a γ (scale n)).TreeParams D 1 (Sizes.slots (scale n)) (h (scale n))
      (sigma (scale n)) c)
    (hg : ready (mesh a (scale n)) (mesh γ (scale n)) (scale n) D = true) :
    ∃ T : Stored a γ (scale n) n D, Certified P c T ∧
      box T.pack = assemble (mesh a (scale n)) (mesh γ (scale n)) P := by
  have ht' : 0 < scale n := by omega
  have htau : ((1/(scale n:ℚ)^4 : ℚ):ℝ) = (parameters a γ (scale n)).τ := by
    simp [parameters,tol]
  obtain ⟨T,hT,he⟩ := preprocess_spec P hn (checks_fit a γ (scale n)) htau hs
    _ _ _ (depth_ok n (shrink_pos _) (shrink_lt ht')) (rad_depth_ok ht' hd) (fuel_ok ht hn)
  refine ⟨T,hT,?_⟩
  rw [assemble,if_pos hg,algorithm,settings_eq,he]
  rfl

theorem assemble_spec (P : Words n D) (hn : 0 < n) (hc : 1 < c) (ha : a = 1-1/c)
    (hg : ready (mesh a (scale n)) (mesh γ (scale n)) (scale n) D = true) :
    ∃ T : Stored a γ (scale n) n D, Certified P c T ∧
      box T.pack = assemble (mesh a (scale n)) (mesh γ (scale n)) P := by
  obtain ⟨ht,hd,hs⟩ := guarded hc ha hg
  exact assemble_params P hn ht hd hs hg

theorem assemble_correct (P : Words n D) (hn : 0 < n) (hc : 1 < c) (ha : a = 1-1/c)
    (γ : ℝ) :
    Correct (assemble (mesh a (scale n)) (mesh γ (scale n)) P) P c := by
  by_cases hg : ready (mesh a (scale n)) (mesh γ (scale n)) (scale n) D = true
  · obtain ⟨T,hT,he⟩ := assemble_spec P hn hc ha hg
    have hp : 0 < scale n := by have := (guarded hc ha hg).1; omega
    have hb : 0 < (parameters a γ (scale n)).b := by change 0 < scale n^32; positivity
    rw [← he]
    intro y
    obtain ⟨i,_,h,hc'⟩ := hT.nearest y
    exact ⟨i,(T.pack_answer hb P y).trans h,hc'⟩
  · rw [assemble,if_neg hg]
    exact scan_correct P hn hc

/-- Correct for every n > 0, every dimension, every query and every
radius. In particular the guard does not require asymptotic advice. -/
theorem index_correct {c u : ℚ} (P : Words n D) (hn : 0 < n)
    (hc : 1 < (c:ℝ)) (hu : 0 ≤ (u:ℝ)) :
    Correct (index c u P) P (c:ℝ) := by
  rw [index,first_eq,second_eq hc hu]
  exact assemble_correct P hn hc rfl _

theorem index_promised {c u : ℚ} (P : Words n D) (hc : 1 < (c:ℝ)) (hu : 0 ≤ (u:ℝ))
    (y : Fin D → Bool) (r : ℝ) (hne : ∃ i, (hamming (P i) y:ℝ) ≤ r) :
    ∃ j, (index c u P).answer P y = some j ∧ (hamming (P j) y:ℝ) ≤ (c:ℝ)*r := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨j,hj,h⟩ := index_correct P (Nat.zero_le i.val |>.trans_lt i.isLt) hc hu y
  exact ⟨j,hj,(h i).trans (mul_le_mul_of_nonneg_left hi (by linarith))⟩

/-- The extra factor Z^k admits any fixed polynomial local cost. The
stored representation includes the finite lookup tables and the raw data. -/
structure Efficient (I : Data n D) (P : Words n D) (c u q η a γ : ℝ) (k : ℕ) : Prop where
  correct : Correct I P c
  construction : ∃ T : Stored a γ (scale n) n D, ∃ w, box T.pack = I ∧ Certified P c T ∧
    Scale.Tree.Assembled (fun i => embed (P i)) (h (scale n)) Finset.univ T w ∧
    (↑(localSize a γ (scale n) ^ k * (w+n*(D+1)+I.tree.cells):ℕ):ℝ) ≤ (n:ℝ)^(1+u+η)
  query (y : Fin D → Bool) :
    (↑(localSize a γ (scale n) ^ k * I.tree.ticks y:ℕ):ℝ) ≤ (n:ℝ)^(q+η)

theorem efficient_box {I : Index a γ (scale n) n D}
    (hi : Indexed P c u q η k I) : Efficient (box I) P c u q η a γ k := by
  obtain ⟨T,w,he,ht,hs,hw⟩ := hi.construction
  exact ⟨hi.nearest,⟨T,w,congrArg box he,ht,hs,hw⟩,hi.query⟩

/-- For arbitrary real constants the executable procedure takes just
two integer mesh indices. -/
theorem algorithm_alrw (hc : 1 < c) (hu : 0 ≤ u) (hq : 0 ≤ q)
    (hb : √(2*c-1) ≤ c*√q + (c-1)*√u) (d k : ℕ) (hη : 0 < η) :
    let a := 1-1/c
    let γ := ratio a u
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, (D:ℝ) ≤ (log n)^d → ∀ P : Words n D,
      Efficient (assemble (mesh a (scale n)) (mesh γ (scale n)) P) P c u q η a γ k := by
  intro a γ
  have ha : a = 1-1/c := rfl
  obtain ⟨hp,hl⟩ := angle_range hc ha
  have hg : Target a γ := ratio_ok hp hl
  have hu' : updateExp a γ ≤ u := data_fit hp hl hu
  have hq' : queryExp a γ ≤ q := query_fit hc ha hu hq hb
  filter_upwards [scale_top.eventually (eventual_ready hg),
    scale_top.eventually (cost_at_scale hg hu' hq' hη (k+10)),
    scale_dimension d, eventually_gt_atTop (0:ℕ)] with n hs hk hd hn
  intro D hD P
  have hdim : D ≤ high (scale n) := by exact_mod_cast hD.trans hd
  have hg' := hs D hdim
  have ht : 0 < scale n := by have := (guarded hc ha hg').1; omega
  obtain ⟨T,hT,he⟩ := assemble_spec P hn hc ha hg'
  rw [← he]
  exact efficient_box (compiled ht hdim hT (hk n hn (scale_lower hn) D hdim P c T hT))

/-- The full tradeoff for rational approximation and space inputs.
Every stored bit table is built by a single executable function of the data. -/
theorem index_alrw {c u : ℚ} (hc : 1 < (c:ℝ)) (hu : 0 ≤ (u:ℝ)) (hq : 0 ≤ q)
    (hb : √(2*(c:ℝ)-1) ≤ (c:ℝ)*√q + ((c:ℝ)-1)*√(u:ℝ)) (d k : ℕ) (hη : 0 < η) :
    let a := 1-1/(c:ℝ)
    let γ := ratio a (u:ℝ)
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ, (D:ℝ) ≤ (log n)^d → ∀ P : Words n D,
      Efficient (index c u P) P c u q η a γ k := by
  intro a γ
  filter_upwards [algorithm_alrw hc hu hq hb d k hη] with n hh
  intro D hD P
  rw [index,first_eq,second_eq hc hu]
  exact hh D hD P

end
end DetANN.Rational
