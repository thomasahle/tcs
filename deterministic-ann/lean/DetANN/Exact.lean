import DetANN.LargeALRW

/-!
The radius-one structure already detects an exact match. An input
different from a matching word must pay at least 1−k/N in the
normalized sketch, which exceeds the entire additive allowance.
-/
noncomputable section
open Real DetANN.Blocks DetANN.Sizes DetANN.Parity DetANN.Rational
namespace DetANN.Large

variable {n D p k : ℕ} {c : ℝ}

theorem eq_word {x q : Fin D → Bool} (hd : hamming x q = 0) : x = q := by
  rw [dist_card,Finset.card_eq_zero] at hd
  funext i
  by_contra hi
  have hh : i ∈ Finset.univ.filter (fun j => x j ≠ q j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  simp [hd] at hh

theorem unit_margin (hw : Window n p k c) :
    16*(k:ℝ)/size p < 1-1/(size p:ℝ)*(k*1:ℕ) := by
  have ht := hw.scale_ok
  have hk : 0 < (k:ℝ) := by exact_mod_cast hw.pos
  have hh : 32*k ≤ size p := (Nat.le_mul_of_pos_right _ (pow_pos
    (show 0 < scale n by omega) 2)).trans hw.room
  have hl : 32*(k:ℝ) ≤ size p := by exact_mod_cast hh
  have hp : (0:ℝ) < size p := by exact_mod_cast size_pos p
  push_cast
  field_simp
  linarith

theorem sketch_exact (hw : Window n p k c) (P : Words n D)
    (h : Rep p × Fin D → Bin p (k*1)) (hp : Protected P h (k*1) (1/(size p:ℝ)))
    (f x : Fin n) {A B : ℝ} {w : Wide n p (lengthLog p (k*1))}
    (hv : Valid (fun i => sketch (materialize h) (P i)) w (Blocks.depth p)
      (reduced c (scale n)) A B) :
    hamming (P (w.answer f (sketch (materialize h) (P x)))) (P x) = 0 := by
  let y := w.answer f (sketch (materialize h) (P x))
  have hd := hv.bound f (sketch (materialize h) (P x)) x
  have he : hamming (sketch (materialize h) (P x)) (sketch (materialize h) (P x)) = 0 := by
    simp [hamming]
  rw [he,Nat.cast_zero,mul_zero,zero_add,sketch_dist] at hd
  have hl := hp.lower y x
  have hu := hd.trans (padded_loss hw (show 0 < (1:ℕ) by decide))
  rw [Nat.cast_one,mul_one (M := ℝ)] at hu
  by_contra hh
  have hm : 1 ≤ min (hamming (P y) (P x):ℝ) (k*1:ℕ) := by
    have hn : 1 ≤ hamming (P y) (P x) := Nat.pos_of_ne_zero hh
    exact le_min (by exact_mod_cast hn) (by exact_mod_cast Nat.mul_pos hw.pos Nat.one_pos)
  have ht : (0:ℝ) < Fintype.card (Rep p) := by exact_mod_cast Fintype.card_pos
  have hs := mul_lt_mul_of_pos_left ((unit_margin hw).trans_le
    (sub_le_sub_right hm _)) ht
  change total h (P y) (P x) ≤ _ at hu
  linarith

theorem build_exact (hw : Window n p k c) (P : Words n D)
    (hK : 0 < k*1) (hr : 1 ≤ D) (hD : D ≤ 2^((size p)^2)) (γ : ℝ) :
    Correct P c 0 (build p (mesh (1-1/c) (scale n)) (mesh γ (scale n)) k 1 hw.pop hK P) := by
  obtain ⟨A,B,hb⟩ := hw.toBase.exists_leaves rfl γ
  have hp := makeLabels_spec hK P hw.pop hw.max hD
  have hs := sketch_fits hw Nat.one_pos hr hD
  have ht := make_valid hb hs (enough hw.level hs)
    (fun i => sketch (materialize (makeLabels p (k*1) hK P)) (P i))
  rintro q ⟨x,hx⟩
  have he := eq_word (Nat.eq_zero_of_le_zero hx)
  subst q
  rw [build,readGrid_cache,Store.answer]
  refine ⟨_,rfl,?_⟩
  rw [sketch_exact hw P _ hp _ x ht]
  simp

theorem assemble_exact (hc : 1 < c) (hk : c+2 ≤ k) (γ : ℝ) (P : Words n D) :
    Correct P c 0 (assemble (mesh (1-1/c) (scale n)) (mesh γ (scale n)) k 1 P) := by
  unfold assemble
  dsimp only
  split
  next h =>
    have hw := window_of_canBuild hc hk h
    obtain ⟨_,_,_,_,_,hK,hr,hD⟩ := h
    exact build_exact hw P hK hr hD γ
  next => exact correct_scan hc P 0

end DetANN.Large
