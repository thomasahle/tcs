import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace GaussianBRW

/-!
These tiny lemmas make the three scope conditions in the paper explicit.  They
are useful guards against accidentally strengthening the spherical theorem
while refactoring the implementation.
-/

def planarCorrelation (x y : ℝ × ℝ) : ℝ := x.1 * y.1 + x.2 * y.2

noncomputable def unitPlanar (r : ℝ) : ℝ × ℝ := (r, Real.sqrt (1 - r ^ 2))

theorem unitPlanar_self {r : ℝ} (hr : |r| ≤ 1) :
    planarCorrelation (unitPlanar r) (unitPlanar r) = 1 := by
  have habs : 0 ≤ |r| := abs_nonneg r
  have hrad : 0 ≤ 1 - r ^ 2 := by nlinarith [sq_abs r, sq_nonneg (1 - |r|)]
  have hs : (Real.sqrt (1 - r ^ 2)) ^ 2 = 1 - r ^ 2 :=
    Real.sq_sqrt hrad
  simp [unitPlanar, planarCorrelation]
  nlinarith

theorem exact_correlation_is_not_a_monotonicity_claim
    {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) (hst : s < t) :
    ∃ x y z : ℝ × ℝ,
      planarCorrelation x x = 1 ∧
      planarCorrelation y y = 1 ∧
      planarCorrelation z z = 1 ∧
      planarCorrelation x y = s ∧ planarCorrelation x z = t ∧
      planarCorrelation x y ≠ planarCorrelation x z := by
  refine ⟨(1, 0), unitPlanar s, unitPlanar t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [planarCorrelation]
  · exact unitPlanar_self hs
  · exact unitPlanar_self ht
  · simp [unitPlanar, planarCorrelation]
  · simp [unitPlanar, planarCorrelation]
  · simpa [unitPlanar, planarCorrelation] using ne_of_lt hst

theorem finite_bit_generator_has_finite_range
    {m : ℕ} (f : Fin m → ℝ) : (Set.range f).Finite := by
  exact Set.finite_range f

/-! A formal version of the lazy-materialization charging argument.  The
implementation may charge every stored node to a leaf below it together with
one of at most `K` ancestor slots.  Injectivity of that charge map is the only
algorithmic property needed for the cardinality bound. -/
theorem card_nodes_le_card_leaves_mul_slots
    {Nodes Leaves : Type*} [Fintype Nodes] [Fintype Leaves]
    {K : ℕ} (charge : Nodes → Leaves × Fin K)
    (hcharge : Function.Injective charge) :
    Fintype.card Nodes ≤ Fintype.card Leaves * K := by
  calc
    Fintype.card Nodes ≤ Fintype.card (Leaves × Fin K) :=
      Fintype.card_le_of_injective charge hcharge
    _ = Fintype.card Leaves * K := by simp

theorem lazy_materialization_node_bound
    {Nodes Leaves : Type*} [Fintype Nodes] [Fintype Leaves]
    {k : ℕ} (charge : Nodes → Leaves × Fin (k + 1))
    (hcharge : Function.Injective charge) :
    Fintype.card Nodes ≤ (k + 1) * Fintype.card Leaves := by
  have h := card_nodes_le_card_leaves_mul_slots charge hcharge
  simpa [Nat.mul_comm, Nat.add_comm, Nat.add_left_comm] using h

end GaussianBRW
