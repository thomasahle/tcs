import DetANN.Algorithm

/-!
Run the illustrated lookup, two one-bit constructions, rational
rounding, averaging and the public index on small inputs. The toy
budgets exercise both recursive cases independently of the size guard.
-/
open DetANN Lookup
namespace Example

def x (i : Fin 3) : Bool := i.val != 1

def A : Lookup.Matrix 3 2 :=
  freeze fun j i => if j.val == 0 then i.val != 1 else i.val != 0

def gate : Gate 3 2 1 2 :=
  .caps (Vector.ofFn fun _ => A) (Vector.ofFn fun _ => Vector.ofFn fun l =>
    Vector.ofFn fun a =>
      let lo := a.val % 7
      let hi := a.val / 7
      if l.val == 0 then decide (hi ≤ lo) else decide (lo ≤ hi))

def P (i : Fin 4) (j : Fin 3) : Bool :=
  match i.val with
  | 0 => j.val == 0
  | 1 => true
  | 2 => j.val == 2
  | _ => j.val == 1

def tree : Packed 3 2 1 2 (Fin 4) :=
  .node [2] gate [(.radius, .leaf 1), (.size none, .empty),
    (.size (some (0,0)), .leaf 0), (.size (some (0,1)), .leaf 3)]

#guard (address A x).val == 26
#guard gate.accept x (some (0,0))
#guard !(gate.accept x (some (0,1)))
#guard !(gate.accept x none)
#guard tree.candidates x == [2,1,0]
#guard tree.answer P x == some 0
#guard tree.cells == 125
#guard tree.ticks x == 63

def repeated : Packed 3 2 1 2 (Fin 4) :=
  .node [1] .direct [(.size none, .leaf 1), (.size (some (0,0)), .leaf 0)]

#guard repeated.candidates x == [1,1]
#guard repeated.answer P x == some 1
#guard (Packed.empty : Packed 3 2 1 2 (Fin 4)).answer P x == none

open DetANN.Rational

/-- Two antipodal words on the one-dimensional sphere. -/
def tiny (i : Fin 2) (_ : Fin 1) : Bool := i.val == 1

/-- Small budgets to exercise the construction. The general finite
theorem is for the guarded algorithm, not this toy parameter choice. -/
def recipeOne (B : ℕ) : Recipe :=
  ⟨B,1,1,1,1,2,1,1,1,1/2,⟨1/10,1/10,1/2,1,1,1/4⟩⟩

def builtCaps := preprocess (recipeOne 1) 3 tiny
def peeled := preprocess (recipeOne 2) 3 tiny

#guard builtCaps.candidates (tiny 0) == [0,0]
#guard builtCaps.candidates (tiny 1) == [0,1]
#guard builtCaps.answer tiny (tiny 0) == some 0
#guard builtCaps.answer tiny (tiny 1) == some 1
#guard builtCaps.cells == 109
#guard peeled.candidates (tiny 0) == [0,1]
#guard peeled.candidates (tiny 1) == [0,1]
#guard peeled.answer tiny (tiny 0) == some 0
#guard peeled.answer tiny (tiny 1) == some 1
#guard peeled.cells == 55

#guard first 2 10 == 50
#guard second 2 0 10 == 50
#guard second 2 (1/3) 10 == 100
#guard second 2 1 10 == 136
#guard second 2 4 10 == 200
#guard quad (List.finRange 8) 2 (fun z => if z 0 && z 7 then (1:ℚ) else 0) == 1/4
#guard leaves 8 2 == 129
#guard leaves 32 2 == 2049

#guard (index 2 (1/3) tiny).answer tiny (tiny 1) == some 1
#guard (index 2 0 P).answer P x == some 0
#guard (index 2 3 P).answer P (P 3) == some 3

end Example
