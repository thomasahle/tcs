import DetANN.Builder
import DetANN.QuadratureSize

/-!
Rational arithmetic for all operational parameters. For general real
tradeoff constants the two mesh indices are the only required inputs.
No real numbers are used in the executable procedure.
-/
open DetANN.Sizes
namespace DetANN.Rational

def slope (G t : ℕ) := (G:ℚ)/(t:ℚ)^2
def angleCut (A t : ℕ) := slope A t - 4/(t:ℚ)^2
def budget (A G t : ℕ) : ℚ :=
  let α := angleCut A t
  let β := slope G t
  let E := (1 + β^2 - 2*α*β)/(1-α^2)
  let C := 4 + 4/β
  E * ((t:ℚ)^4 + (2*C+8)*(t:ℚ)^2 + C^2 + 4*C + 2)

def samples (A G t : ℕ) := ⌈16 * (maps t:ℚ) * (1+1/(t:ℚ))^((t+1)*⌈budget A G t⌉₊)⌉₊

def cap (T W t : ℕ) :=
  ⌈4 * (T:ℚ) * (1/(1+1/(t:ℚ))^(t*W^2)) + 8*(maps t:ℚ)⌉₊

def checks (A G t : ℕ) : Tests :=
  ⟨1/(t:ℚ)^4,1/(2:ℚ)^(20*h t),1/(1+1/(t:ℚ))^(t*h t),
    2*(t:ℚ)^4,(slope G t)^2 * (2*(t:ℚ)^4),(angleCut A t)^2⟩

def settings (A G t : ℕ) : Recipe :=
  let T := samples A G t
  ⟨Sizes.slots t,h t,b t,maps t,t^64,T,h t,cap T (t^2) t,cap T G t,1/(t:ℚ)^4,checks A G t⟩

def fuel (n t : ℕ) := n+1+radDepth t

variable {n D t : ℕ}

/-- The fixed-scale algorithm from the two integer mesh indices. -/
def algorithm (A G : ℕ) (P : Words n D) :=
  preprocess (settings A G (scale n)) (fuel n (scale n)) P

noncomputable section
open Real Filter Topology
variable {a γ : ℝ}

theorem ceil_cast (q : ℚ) : ⌈q⌉₊ = ⌈(q:ℝ)⌉₊ := by
  apply Nat.ceil_congr
  intro i
  rw [← Rat.cast_le (K := ℝ)]
  simp

theorem floor_cast (q : ℚ) : ⌊q⌋₊ = ⌊(q:ℝ)⌋₊ := by
  apply Nat.floor_congr
  intro i
  rw [← Rat.cast_le (K := ℝ)]
  simp

theorem slope_cast (a : ℝ) (t : ℕ) : (slope (mesh a t) t:ℝ) = rounded a t := by
  simp [slope,rounded]

theorem cut_cast (a : ℝ) (t : ℕ) : (angleCut (mesh a t) t:ℝ) = cutoff a t := by
  simp [angleCut,cutoff,slope_cast]

theorem budget_cast (a γ : ℝ) (t : ℕ) :
    (budget (mesh a t) (mesh γ t) t:ℝ) = logBudget a γ t := by
  simp [budget,logBudget,energy,gap,cut_cast,slope_cast]

theorem samples_eq (a γ : ℝ) (t : ℕ) :
    samples (mesh a t) (mesh γ t) t = draws a γ t := by
  rw [samples,ceil_cast,ceil_cast (budget _ _ _),budget_cast]
  simp [draws,inflation]

theorem cap_eq (a γ w : ℝ) (t : ℕ) :
    cap (draws a γ t) (mesh w t) t = Sizes.degree a γ w t := by
  rw [cap,ceil_cast]
  simp [Sizes.degree,hitBound]

theorem checks_fit (a γ : ℝ) (t : ℕ) :
    Fits (checks (mesh a t) (mesh γ t) t) (parameters a γ t) := by
  have hh : threshold t ^ 2 = 2*(t:ℝ)^4 := by linarith [threshold_sq t]
  constructor <;> simp [checks,parameters,tol,err,shrink,slope_cast,cut_cast,hh,
    mul_pow (rounded γ t) (threshold t)]

theorem settings_eq (a γ : ℝ) (t : ℕ) :
    settings (mesh a t) (mesh γ t) t =
      recipe (parameters a γ t) (Sizes.slots t) (h t) (1/(t:ℚ)^4)
        (checks (mesh a t) (mesh γ t) t) := by
  have hm : mesh 1 t = t^2 := by rw [mesh,one_mul,← Nat.cast_pow,Nat.floor_natCast]
  unfold settings
  rw [samples_eq]
  dsimp only
  rw [← hm,cap_eq,cap_eq]
  rfl

theorem fuel_ok (ht : 2 ≤ t) (hn : 0 < n) :
    depth n (shrink t) + radDepth t ≤ fuel n t := by
  have hp : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hp' : (0:ℝ) < t := by linarith
  have hlog : 1 ≤ -log (shrink t) := by
    have hh := (shrink_gap (show 0 < t by omega)).2.1
    have he := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hp
    have hu : log (shrink t) / (t:ℝ)^4 ≤ -1/2 := by linarith
    rw [div_le_iff₀ (by positivity)] at hu
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hp 4]
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hh := (div_le_self (log_nonneg h₁) hlog).trans (log_le_self (Nat.cast_nonneg n))
  have hd := Nat.floor_mono hh
  rw [Nat.floor_natCast] at hd
  exact Nat.add_le_add_right (Nat.add_le_add_right hd 1) _

end
end DetANN.Rational
