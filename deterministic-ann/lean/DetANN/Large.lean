import DetANN.SketchAllowance

/-!
A deterministic static index for arbitrary Boolean dimension at a
specified integer radius. Its numerical inputs are the two mesh indices
of the leaf search and an integer upper bound for c+2.
-/
open DetANN.Blocks DetANN.Sizes DetANN.Parity DetANN.Rational
namespace DetANN.Large

variable {n D p r k a g : ℕ}

inductive Store (n D : ℕ) where
  | scan
  | hashed {p K : ℕ} (f : Fin n) (parts : Parts D p K)
      (w : Wide n p (lengthLog p K))

def Store.answer (P : Words n D) (q : Fin D → Bool) : Store n D → Option (Fin n)
  | .scan => (Rational.scan n D).answer P q
  | .hashed f A w => some (w.answer f (sketch A q))

/-- Include the original records, the hash directories and the array
of preimages of hash labels. -/
def Store.cells : Store n D → ℕ
  | .scan => n*(D+1)+1
  | .hashed (p := p) (K := K) _ A w => n*(D+1)+1 + entries A + repeats p * bins p K + w.cells

/-- Include a final distance evaluation in the input dimension. -/
def Store.ticks (q : Fin D → Bool) : Store n D → ℕ
  | .scan => (2*n+2)*(D+1)
  | .hashed (p := p) (K := K) _ A w =>
    (D+1) + entries A + repeats p * bins p K + 2^lengthLog p K + w.ticks (sketch A q)

def build (p a g k r : ℕ) (hn : 0 < n) (hK : 0 < k*r) (P : Words n D) : Store n D :=
  let A := materialize (makeLabels p (k*r) hK P)
  let W := make p a g (Blocks.depth p) (readGrid (cache (fun i => sketch A (P i))))
  .hashed ⟨0,hn⟩ A W

def canBuild (n D p a k r : ℕ) : Prop :=
  0 < n ∧ n ≤ 2^size p ∧ 13 ≤ p ∧ 2 ≤ a ∧ 32*k*(scale n)^2 ≤ size p ∧
  0 < k*r ∧ r ≤ D ∧ D ≤ 2^((size p)^2)

instance (n D p a k r : ℕ) : Decidable (canBuild n D p a k r) := by
  unfold canBuild
  infer_instance

def assemble (a g k r : ℕ) (P : Words n D) : Store n D :=
  let p := power (scale n)
  if h : canBuild n D p a k r then build p a g k r h.1 h.2.2.2.2.2.1 P
  else .scan

def index (c u : ℚ) (r : ℕ) (P : Words n D) : Store n D :=
  assemble (first c (scale n)) (second c u (scale n)) ⌈c+2⌉₊ r P

noncomputable section
open Real Filter Topology

variable {c γ : ℝ} {P : Words n D}

def Correct (P : Words n D) (c : ℝ) (r : ℕ) (S : Store n D) :=
  ∀ q : Fin D → Bool, (∃ i, hamming (P i) q ≤ r) →
    ∃ j, S.answer P q = some j ∧ (hamming (P j) q:ℝ) ≤ c*r

theorem correct_scan (hc : 1 < c) (P : Words n D) (r : ℕ) : Correct P c r .scan := by
  rintro q ⟨x,hx⟩
  have hn : 0 < n := (Nat.zero_le _).trans_lt x.isLt
  obtain ⟨j,hj,h⟩ := scan_correct P hn hc q
  exact ⟨j,hj,(h x).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hx) (by linarith))⟩

theorem correct_build (hw : Window n p k c) (P : Words n D)
    (hK : 0 < k*r) (hr : r ≤ D) (hD : D ≤ 2^((size p)^2)) (γ : ℝ) :
    Correct P c r (build p (mesh (1-1/c) (scale n)) (mesh γ (scale n)) k r hw.pop hK P) := by
  obtain ⟨A,B,hb⟩ := hw.toBase.exists_leaves rfl γ
  have hr' : 0 < r := Nat.pos_of_mul_pos_left hK
  have hp := makeLabels_spec hK P hw.pop hw.max hD
  have hs := sketch_fits hw hr' hr hD
  have ht := make_valid hb hs (enough hw.level hs)
    (fun i => sketch (materialize (makeLabels p (k*r) hK P)) (P i))
  rintro q ⟨x,hx⟩
  rw [build,readGrid_cache,Store.answer]
  exact ⟨_,rfl,wide_answer hw hr' P _ hp _ q x (Nat.cast_le.mpr hx) ht⟩

theorem small_cut {t : ℕ} (hc : 1 < c) (ht : 3 ≤ t) (ha : 2 ≤ mesh (1-1/c) t) :
    1 < reduced c t := by
  have h₀ : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hc' : 0 < c := by linarith
  have hu := (rounded_le (angle_range hc rfl).1.le t)
  have hh : (2:ℝ)/(t:ℝ)^2 ≤ rounded (1-1/c) t :=
    div_le_div_of_nonneg_right (by exact_mod_cast ha) (by positivity)
  have hl : 1-1/c ≤ c-1 := by field_simp; nlinarith [sq_nonneg (c-1)]
  have he : (0:ℝ) < 1/(t:ℝ)^2 := by positivity
  unfold reduced
  linarith [show (2:ℝ)/(t:ℝ)^2 = 2*(1/(t:ℝ)^2) by ring]

theorem window_of_canBuild (hc : 1 < c) (hk : c+2 ≤ k)
    (hb : canBuild n D (power (scale n)) (mesh (1-1/c) (scale n)) k r) :
    Window n (power (scale n)) k c := by
  obtain ⟨hn,hm,hp,ha,hk',_⟩ := hb
  have ht : 3 ≤ scale n := by unfold power at hp; omega
  have hb' : k ≤ size (power (scale n)) :=
    (show k ≤ 32*k by omega).trans
      ((Nat.le_mul_of_pos_right _ (pow_pos (show 0 < scale n by omega) 2)).trans hk')
  exact ⟨⟨hn,hm,by omega,ht,small_cut hc ht ha,
    (show c ≤ k by linarith).trans (Nat.cast_le.mpr hb')⟩,hp,hk,hk'⟩

theorem assemble_correct (hc : 1 < c) (hk : c+2 ≤ k) (γ : ℝ) (r : ℕ) (P : Words n D) :
    Correct P c r (assemble (mesh (1-1/c) (scale n)) (mesh γ (scale n)) k r P) := by
  unfold assemble
  dsimp only
  split
  next h =>
    have hw := window_of_canBuild hc hk h
    obtain ⟨_,_,_,_,_,hK,hr,hD⟩ := h
    exact correct_build hw P hK hr hD γ
  next => exact correct_scan hc P r

theorem coefficient_cast (c : ℚ) : ⌈c+2⌉₊ = ⌈(c:ℝ)+2⌉₊ := by rw [ceil_cast]; simp

/-- For every finite data set, dimension, integer radius and query. -/
theorem index_promised {c u : ℚ} (P : Words n D) (r : ℕ)
    (hc : 1 < (c:ℝ)) (hu : 0 ≤ (u:ℝ)) :
    Correct P (c:ℝ) r (index c u r P) := by
  rw [index,first_eq,second_eq hc hu,coefficient_cast]
  exact assemble_correct hc (Nat.le_ceil _) _ _ _

end
end DetANN.Large
