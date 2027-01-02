import DetANN.SketchArray

/-!
Fit the padded sketch into the block recursion. Its total additive error
is small enough to pay for using the same leaf parameters at every radius.
-/
open DetANN.Blocks DetANN.Sizes
namespace DetANN.Parity

def stretch (p : ℕ) := 2^(24+8*p)

theorem stretch_eq (p : ℕ) : stretch p = 16 * repeats p * (size p)^2 := by
  unfold stretch repeats size
  rw [show (16:ℕ) = 2^4 from rfl,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
  congr 1
  omega

theorem repeats_le (p : ℕ) : repeats p ≤ stretch p := by
  rw [stretch_eq]
  exact (show repeats p ≤ 16*repeats p by omega).trans
    (Nat.le_mul_of_pos_right _ (pow_pos (size_pos p) _))

variable {n D p k r : ℕ} {c : ℝ}

theorem length_bound (hw : Window n p k c) (hr : 0 < r) :
    2^lengthLog p (k*r) ≤ stretch p * r := by
  apply (padded_bound p (Nat.mul_pos hw.pos hr)).trans
  rw [stretch_eq,bins]
  calc
    _ ≤ 2*(repeats p * (8*(size p*r)*size p)) := by gcongr; exact hw.small
    _ = _ := by ring

theorem sketch_fits (hw : Window n p k c) (hr : 0 < r) (hr' : r ≤ D)
    (hD : D ≤ 2^((size p)^2)) :
    lengthLog p (k*r) ≤ limit p := by
  have hp := hw.large
  have hs : p < size p := Nat.lt_two_pow_self
  have he : 24+8*p ≤ (size p)^2 := by nlinarith
  have hl := length_bound hw hr
  have hu : 2^lengthLog p (k*r) ≤ 2^limit p := by
    refine hl.trans ?_
    unfold stretch limit
    rw [two_mul,pow_add 2 ((size p)^2)]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he) (hr'.trans hD)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hu

theorem sketch_margin (hw : Window n p k c) :
    reduced c (scale n) + 16*k/(size p:ℝ) + 1/(size p:ℝ)*(k+2) ≤ c := by
  have h₀ : (0:ℝ) < scale n := by exact_mod_cast (show 0 < scale n by have := hw.scale_ok; omega)
  have h₁ : (0:ℝ) < size p := by exact_mod_cast size_pos p
  have h₂ : (1:ℝ) ≤ k := by exact_mod_cast hw.pos
  have h₃ : 32*(k:ℝ)*(scale n:ℝ)^2 ≤ size p := by exact_mod_cast hw.room
  unfold reduced
  field_simp
  linarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg (scale n:ℝ)),sq_nonneg (scale n:ℝ)]

theorem padded_loss (hw : Window n p k c) (hr : 0 < r) :
    (Blocks.loss p (Blocks.depth p):ℝ)*2^lengthLog p (k*r) ≤
      16*k/(size p:ℝ)*Fintype.card (Rep p)*r := by
  have hs : (1:ℝ) ≤ size p := by exact_mod_cast size_pos p
  have hp : (0:ℝ) < size p := by linarith
  have hl : (2:ℝ)^lengthLog p (k*r) ≤ 2*((repeats p:ℝ)*bins p (k*r)) := by
    exact_mod_cast padded_bound p (Nat.mul_pos hw.pos hr)
  apply le_trans (mul_le_mul (loss_final hw.large) hl (by positivity) (by positivity))
  rw [Fintype.card_fin,bins]
  push_cast
  have h := one_le_pow₀ (n := 6) hs
  have hk : (0:ℝ) < k := by exact_mod_cast hw.pos
  have ht : (0:ℝ) < repeats p := by exact_mod_cast repeats_pos p
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h hk.le]

noncomputable section

open DetANN.Rational

theorem wide_answer (hw : Window n p k c) (hr : 0 < r) (P : Words n D)
    (h : Rep p × Fin D → Bin p (k*r)) (hp : Protected P h (k*r) (1/(size p:ℝ)))
    (f : Fin n) (q : Fin D → Bool) (x : Fin n) (hn : (hamming (P x) q:ℝ) ≤ r)
    {A B : ℝ} {w : Wide n p (lengthLog p (k*r))}
    (hv : Valid (fun i => sketch (materialize h) (P i)) w (Blocks.depth p)
      (reduced c (scale n)) A B) :
    (hamming (P (w.answer f (sketch (materialize h) q))) q:ℝ) ≤ c*r := by
  have hd := hv.bound f (sketch (materialize h) q) x
  rw [sketch_dist,sketch_dist] at hd
  exact hp.promised (by positivity) hw.valid.le hw.coefficient (sketch_margin hw)
    hr q x _ hn (hd.trans (add_le_add_right (padded_loss hw hr) _))

end
end DetANN.Parity
