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

def pairDot (z y : ℝ × ℝ) : ℝ := z.1 * y.1 + z.2 * y.2

def boxSupport (z : ℝ × ℝ) (w₁ w₂ : ℝ) : ℝ :=
  w₁ * |z.1| + w₂ * |z.2|

theorem pairDot_abs_le_boxSupport {z y : ℝ × ℝ} {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hy₁ : |y.1| ≤ w₁) (hy₂ : |y.2| ≤ w₂) :
    |pairDot z y| ≤ boxSupport z w₁ w₂ := by
  have h₁ : |z.1 * y.1| ≤ |z.1| * w₁ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hy₁ (abs_nonneg _)
  have h₂ : |z.2 * y.2| ≤ |z.2| * w₂ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hy₂ (abs_nonneg _)
  unfold pairDot boxSupport
  calc
    |z.1 * y.1 + z.2 * y.2| ≤ |z.1 * y.1| + |z.2 * y.2| := abs_add_le _ _
    _ ≤ |z.1| * w₁ + |z.2| * w₂ := add_le_add h₁ h₂
    _ = w₁ * |z.1| + w₂ * |z.2| := by ring

theorem pairDot_box_lower_upper {z y : ℝ × ℝ} {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hy₁ : |y.1| ≤ w₁) (hy₂ : |y.2| ≤ w₂) :
    -boxSupport z w₁ w₂ ≤ pairDot z y ∧
      pairDot z y ≤ boxSupport z w₁ w₂ := by
  have habs := pairDot_abs_le_boxSupport (z := z) hw₁ hw₂ hy₁ hy₂
  exact ⟨(neg_le_neg habs).trans (neg_abs_le _),
    (le_abs_self _).trans habs⟩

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
