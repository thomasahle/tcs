import DetANN.Hamming

/-!
Query decisions can be compiled into finite arrays. For each sign row,
accumulate a shifted integer dot product. The output is a digit of
the address of a precomputed Boolean cell. The compiler specifies a
finite table by its entries. The query code uses only natural numbers,
arrays and bits.
-/
open Real Finset
namespace DetANN

namespace Lookup

variable {ι : Type*} [Fintype ι] {D b M T : ℕ}

def contribution (s x : Bool) : ℕ := if x then (if s then 2 else 0) else 1

def digit (s x : ι → Bool) : Symbol (Fintype.card ι * 1) :=
  ⟨∑ i, contribution (s i) (x i), by
    have h := sum_le_card_nsmul univ (fun i => contribution (s i) (x i)) 2
      (fun i _ => by dsimp only; cases s i <;> cases x i <;> decide)
    simp only [card_univ, smul_eq_mul] at h
    omega⟩

theorem read_digit (s x : ι → Bool) :
    readSymbol (digit s x) = ip (signs s) (embed x) := by
  have he (i : ι) : (contribution (s i) (x i):ℝ) - 1 = signs s i * embed x i := by
    cases hs : s i <;> cases hx : x i <;> norm_num [contribution,signs,bitSign,embed,hs,hx]
  unfold ip
  simp only [← he, sum_sub_distrib]
  simp [readSymbol,digit]

abbrev radix (D : ℕ) := 2 * (Fintype.card (Fin D) * 1) + 1
abbrev Address (D b : ℕ) := Fin (radix D ^ b)
abbrev Matrix (D b : ℕ) := Vector (Vector Bool D) b
abbrev Slot (M T : ℕ) := Fin M × Fin T

theorem get_fn {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by simp [Vector.get]

theorem get_as_fn {α : Type*} {n : ℕ} (f : Fin n → α) :
    (Vector.ofFn f).get = f := funext (get_fn f)

def freeze (A : Mat (Fin b) (Fin D)) : Matrix D b :=
  Vector.ofFn fun i => Vector.ofFn (A i)

def address (A : Matrix D b) (x : Fin D → Bool) : Address D b :=
  finFunctionFinEquiv fun i => digit (A.get i).get x

theorem address_freeze (A : Mat (Fin b) (Fin D)) (x : Fin D → Bool) :
    address (freeze A) x = finFunctionFinEquiv (fun i => digit (A i) x) := by
  simp only [address,freeze,get_fn,get_as_fn]

/-- Every stored field is an integer or a finite array of bits. -/
inductive Gate (D b M T : ℕ) where
  | direct
  | caps (signs : Vector (Matrix D b) M)
      (bits : Vector (Vector (Vector Bool (radix D ^ b)) T) M)

def Gate.accept (g : Gate D b M T) (x : Fin D → Bool) : Option (Slot M T) → Bool
  | none => match g with
    | .direct => true
    | .caps _ _ => false
  | some (j,l) => match g with
    | .direct => false
    | .caps A table => ((table.get j).get l).get (address (A.get j) x)

end Lookup

noncomputable section
open scoped Classical
namespace Scale

variable {D : ℕ} (s : Scale)

theorem projection_key (hb : 0 < s.b) (p : Vec (Fin D))
    (A : s.Map (Fin D)) (x : Fin D → Bool) :
    unit (project A (unit (embed x-p))) =
      unit (s.raw 1 p A (fun i => Lookup.digit (A i) x)) := by
  let r := (√(Fintype.card (Fin s.b):ℝ))⁻¹
  have hr : 0 < r := by
    have hp : 0 < (Fintype.card (Fin s.b):ℝ) := by simpa using hb
    unfold r
    positivity
  have he : project A (embed x-p) = r • s.raw 1 p A (fun i => Lookup.digit (A i) x) := by
    funext i
    simp only [project, ip_sub_right, Pi.smul_apply, smul_eq_mul, raw, Lookup.read_digit,
      r, div_eq_mul_inv, mul_comm]
  rw [normalize_project, he, unit_scale hr]

theorem normalized_pos {ι : Type*} [Fintype ι] (v : Vec ι) :
    0 < sqn (unit v) ↔ 0 < sqn v := by
  by_cases hv : v = 0
  · simp [hv,unit,sqn]
  · simp [sqn_unit (sqn_pos hv),sqn_pos hv]

def cellBit (p : Vec (Fin D)) (f : s.Plan (Fin D)) (live : s.Index → Bool)
    (j : Fin s.maps) (l : Fin s.draws) (a : Lookup.Address D s.b) : Bool :=
  let v := unit (s.raw 1 p (s.projMap f j) (finFunctionFinEquiv.symm a))
  decide (live (j,l) = true ∧ 0 < sqn v ∧ hit centre v (s.γ*s.u) (f.tapes j l))

def compileGate : s.Rule (Fin D) → Lookup.Gate D s.b s.maps s.draws
  | .direct => .direct
  | .caps p f live => .caps
      (Vector.ofFn fun j => Lookup.freeze (s.projMap f j))
      (Vector.ofFn fun j => Vector.ofFn fun l => Vector.ofFn (s.cellBit p f live j l))

theorem compileGate_accept (hb : 0 < s.b) (rule : s.Rule (Fin D))
    (x : Fin D → Bool) (i : Option s.Index) :
    (s.compileGate rule).accept x i = true ↔ s.enter rule (embed x) i := by
  cases rule with
  | direct => cases i <;> simp [compileGate, Lookup.Gate.accept, enter]
  | caps p f live =>
    rcases i with _|⟨j,l⟩
    · simp [compileGate, Lookup.Gate.accept, enter]
    simp only [compileGate, Lookup.Gate.accept, Lookup.get_fn,
      Lookup.address_freeze, cellBit, Equiv.symm_apply_apply, decide_eq_true_eq, enter]
    rw [← s.projection_key hb, normalized_pos]

end Scale
end
end DetANN
