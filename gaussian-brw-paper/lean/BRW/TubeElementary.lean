import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Constructions

namespace GaussianBRW

/-! Finite path bookkeeping for the tube argument.  These definitions are
purely deterministic.  They isolate the implication from a path staying in a
box to the corresponding endpoint event, which is used repeatedly in the
probability estimates in the paper. -/

def prefixSum (y : List (ℝ × ℝ)) (j : ℕ) : ℝ × ℝ :=
  (y.take j).sum

def boxTubePath (y : List (ℝ × ℝ)) (w₁ w₂ : ℝ) : Prop :=
  ∀ j ≤ y.length,
    |(prefixSum y j).1| ≤ w₁ ∧ |(prefixSum y j).2| ≤ w₂

theorem boxTubePath_endpoint {y : List (ℝ × ℝ)} {w₁ w₂ : ℝ}
    (hpath : boxTubePath y w₁ w₂) :
    |(prefixSum y y.length).1| ≤ w₁ ∧
      |(prefixSum y y.length).2| ≤ w₂ := by
  exact hpath y.length le_rfl

theorem prefixSum_length (y : List (ℝ × ℝ)) :
    prefixSum y y.length = y.sum := by
  simp [prefixSum]

theorem boxTubePath_endpoint_sum {y : List (ℝ × ℝ)} {w₁ w₂ : ℝ}
    (hpath : boxTubePath y w₁ w₂) :
    |y.sum.1| ≤ w₁ ∧ |y.sum.2| ≤ w₂ := by
  have h := boxTubePath_endpoint hpath
  rw [prefixSum_length] at h
  exact h

/-- A Euclidean product norm bounds each coordinate.  This is the deterministic
geometric step used after controlling a Gaussian walk in product norm. -/
theorem norm_pair_coord_le {x y r : ℝ} (h : ‖(x, y)‖ ≤ r) :
    |x| ≤ r ∧ |y| ≤ r := by
  constructor
  · have hx : ‖x‖ ≤ ‖(x, y)‖ := norm_fst_le (x, y)
    simpa [Real.norm_eq_abs] using hx.trans h
  · have hy : ‖y‖ ≤ ‖(x, y)‖ := norm_snd_le (x, y)
    simpa [Real.norm_eq_abs] using hy.trans h

/-- A path event implies its endpoint event.  This implication is used in the
node-count and second-moment estimates. -/
theorem all_prefixes_imply_endpoint {ι : Type*} [Preorder ι]
    {f : ι → Prop} {j : ι} (hpath : ∀ t, t ≤ j → f t) : f j :=
  hpath j le_rfl

end GaussianBRW
