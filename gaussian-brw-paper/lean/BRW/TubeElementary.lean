import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Constructions

namespace GaussianBRW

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
