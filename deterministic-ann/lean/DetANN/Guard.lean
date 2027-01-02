import DetANN.Mesh

/-!
Scalar guards. Inadequate parameter ranges can be detected before
materializing any filter table. A single rational bound on the joint
log cost handles both the tape length and the deletion probability.
-/
open DetANN.Sizes
namespace DetANN.Rational

def angularCheck (A G t : ℕ) :=
  let α := angleCut A t
  let β := slope G t
  decide (0 < α ∧ α < 1 ∧ α ≤ β ∧ α*β ≤ 1 ∧
    budget A G t / (t:ℚ)^4 + 10 ≤ (t:ℚ)/9)

def projectionCheck (D t : ℕ) :=
  let δ : ℚ := 1/(t:ℚ)^4
  let ε : ℚ := 1/(2:ℚ)^(20*h t)
  let row : ℕ → ℚ := fun p => 4 * 8 * (p:ℚ) * (8 * (2*(p:ℚ)))^2
  let tensor : ℚ := (D:ℚ)^4 * (4*8/(maps t:ℚ))
  decide (δ ≤ 1/5 ∧ row 1 / (b t:ℚ) + δ^2/1000 ≤ δ^2/100 ∧
    tensor / (δ^2/1000)^2 + (maps t:ℚ)*(2*(row (h t)/(b t:ℚ)/δ^2)^h t)/ε < 1)

def sparsityCheck (t : ℕ) :=
  let p := 1/(2:ℚ)^(18*h t)
  let ε := 1/(2:ℚ)^(20*h t)
  let r := 1/(1+1/(t:ℚ))^(t*h t)
  decide (((t:ℚ)^2)^2 * (p + 3*ε) ≤ r^2/2 ∧
    (h t:ℚ)^2*p < 1 ∧ 4 ≤ (Sizes.slots t:ℚ)*p*r)

def ready (A G t D : ℕ) : Bool :=
  decide (2 ≤ t ∧ D ≤ high t) && angularCheck A G t &&
    decide (b t * (2*D+1) ≤ maps t) && projectionCheck D t && sparsityCheck t

noncomputable section
open Real Filter Topology
variable {a γ c : ℝ} {D t : ℕ}

private theorem bridge_le (x y : ℚ) : x ≤ y ↔ (x:ℝ) ≤ (y:ℝ) := Rat.cast_le.symm
private theorem bridge_lt (x y : ℚ) : x < y ↔ (x:ℝ) < (y:ℝ) := Rat.cast_lt.symm

theorem angular_spec (a γ : ℝ) (t : ℕ) :
    angularCheck (mesh a t) (mesh γ t) t = true ↔
      Target (cutoff a t) (rounded γ t) ∧ logBudget a γ t / (t:ℝ)^4 + 10 ≤ (t:ℝ)/9 := by
  simp only [angularCheck,decide_eq_true_eq,bridge_le,bridge_lt]
  push_cast
  rw [cut_cast,slope_cast,budget_cast]
  exact ⟨fun ⟨h₁,h₂,h₃,h₄,h₅⟩ => ⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩,
    fun ⟨h,h₅⟩ => ⟨h.pos,h.lt,h.lo,h.hi,h₅⟩⟩

theorem projection_spec (D : ℕ) (ht : 0 < t) :
    projectionCheck D t = true ↔ ProjectionParams D (b t) (maps t) (h t) (tol t) (err t) := by
  simp only [projectionCheck,decide_eq_true_eq,bridge_le,bridge_lt]
  push_cast
  refine ⟨fun ⟨h₁,h₂,h₃⟩ => ⟨by unfold h; positivity,tol_pos ht,h₁,
    by unfold err; positivity,?_,?_⟩,fun h => ⟨h.small,?_,?_⟩⟩
  · simpa only [rowCost,momentC,tol,Nat.cast_one] using h₂
  · exact h₃
  · simpa only [rowCost,momentC,tol,Nat.cast_one] using h.variance
  · exact h.bound

theorem sparsity_spec (t : ℕ) :
    sparsityCheck t = true ↔
      ((↑(t^2:ℕ)):ℝ)^2 * (sparse t+3*err t) ≤ shrink t ^ 2/2 ∧
      (h t:ℝ)^2 * sparse t < 1 ∧ 4 ≤ (Sizes.slots t:ℝ)*sparse t*shrink t := by
  simp only [sparsityCheck,decide_eq_true_eq,bridge_le,bridge_lt]
  push_cast
  rfl

theorem ready_spec (a γ : ℝ) (t D : ℕ) :
    ready (mesh a t) (mesh γ t) t D = true ↔
      2 ≤ t ∧ D ≤ high t ∧ Target (cutoff a t) (rounded γ t) ∧
      logBudget a γ t / (t:ℝ)^4 + 10 ≤ (t:ℝ)/9 ∧ b t * (2*D+1) ≤ maps t ∧
      ProjectionParams D (b t) (maps t) (h t) (tol t) (err t) ∧
      ((↑(t^2:ℕ)):ℝ)^2 * (sparse t+3*err t) ≤ shrink t ^ 2/2 ∧
      (h t:ℝ)^2 * sparse t < 1 ∧ 4 ≤ (Sizes.slots t:ℝ)*sparse t*shrink t := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq,angular_spec,sparsity_spec,and_assoc]
  by_cases ht : 2 ≤ t
  · rw [projection_spec D (by omega : 0 < t)]
  · simp [ht]

end
end DetANN.Rational
