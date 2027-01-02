import DetANN.Packed

/-!
Run the three-bit lookup from the illustrated appendix. This tiny table
demonstrates the query representation, without invoking the asymptotic
constructor. All guards execute the ordinary query definitions.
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

end Example
