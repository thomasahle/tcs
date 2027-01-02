import DetANN.Subpoly
import DetANN.Seeds

/-!
Run the illustrated lookup, two one-bit constructions, rational
rounding, averaging, block votes, parity tests and the public indices. The toy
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

/-- A nonzero dot product over the binary field serves the query. -/
def parityHit (w q : Fin 8) : Bool :=
  ((w.val &&& q.val).testBit 0 ^^ (w.val &&& q.val).testBit 1) ^^ (w.val &&& q.val).testBit 2

def nonzero : Finset (Fin 8) := Finset.univ.erase 0
def order : List (Fin 8) := [4,2,1,3,5,6,7]

#guard order.all (fun w => (Seeds.missed parityHit nonzero w).card == 3)
#guard order.all (fun q => (order.filter (fun w => parityHit w q)).length == 4)
#guard Seeds.greedy 4 order parityHit 4 nonzero == [4,2,1]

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

/-- Left and right nominees are 0 and 2. A tie in the left half elects
0, and a 3-to-1 vote at the root elects 2. -/
def price (j i : Fin 4) : ℕ :=
  if j = 0 then i.val else if i = 0 then 8 else i.val

#guard Blocks.play 3 id price 1 [0,1] == 0
#guard Blocks.play 3 id price 1 [2,3] == 2
#guard Blocks.play 3 id price 2 [0,1,2,3] == 2
#guard Blocks.votes 2 (List.finRange 4) == 8

/-- Figure 37 uses positions 1, 2, 3 and buckets a, b, c.
Here both are indexed from 0. Only the middle label is free. -/
def f37 (j : Fin 3) : Bool := j != 2
def fixed37 : Finset (Fin 1 × Fin 3) := {(0,0),(0,2)}
def label37 (u : Fin 3) (z : Fin 1 × Fin 3) : Fin 3 :=
  if z.2 = 0 then 0 else if z.2 = 2 then 1 else u
def tests37 (s : Finset (Fin 1 × Fin 3)) (u : Fin 3) : ℚ × ℚ :=
  (Parity.stat (fun _ => false) f37 none s (label37 u) 0,
   Parity.stat (fun _ => false) f37 (some 2) s (label37 u) 0)

#guard tests37 fixed37 0 == (1/9, -1/3)
#guard tests37 Finset.univ 0 == (1, -1)
#guard tests37 Finset.univ 1 == (-1/3, 1)
#guard tests37 Finset.univ 2 == (-1/3, -1)

def pair (x : Fin 2) (j : Fin 4) : Bool := x == 1 && j.val % 2 == 0
/-- Two repetitions separate the two differing bits, and both put
the two outside coordinates in bucket zero. -/
def checkLabels : Bool :=
  let keys := Blocks.productList 2 4
  let colors := Blocks.chooseTable 0 (List.finRange 3) (Parity.score pair (1/128)) keys
  keys.map colors == [2,0,1,0,2,0,1,0] &&
    (Parity.bucket (Parity.family colors 0) 0).card == 2 &&
    Parity.score pair (1/128) Finset.univ colors == 183299/9216

#guard checkLabels
#guard Parity.encode (fun _ : Fin 4 => (0 : Fin 2)) (pair 1) 0 == false
#guard Parity.encode (fun j : Fin 4 => (⟨j.val/2, by omega⟩ : Fin 2)) (pair 1) 1 == true

def table (x : Fin 2) (j : Fin 2 × Fin 2) : Bool := x == 1 && j.1 == j.2
def checkShifts : Bool :=
  let keys := Blocks.productList 2 2
  let shifts := Blocks.chooseTable 0 (List.finRange 2) (Blocks.score table (1/128)) keys
  keys.map shifts == [1,0,0,0] && Blocks.score table (1/128) Finset.univ shifts == 16383/128

#guard checkShifts
#guard (Large.index 2 0 0 P).answer P (P 1) == some 1
#guard (Large.index 2 0 4 P).answer P (P 3) == some 3
#guard (Large.index 2 0 1 P).answer P x == some 0
#guard Bundle.answer (Bundle.index 2 0 P) P x == some 0
#guard Bundle.answer (Bundle.index 2 0 P) P (P 3) == some 3
#guard Bundle.answer (Bundle.index 2 0 tiny) tiny (tiny 1) == some 1
#guard Bundle.answer (Bundle.index 2 0 (n := 0) (D := 1) Fin.elim0) Fin.elim0 (tiny 0) == none

def zeroBits : Words 2 0 := fun _ => Fin.elim0
#guard Bundle.answer (Bundle.index 2 0 zeroBits) zeroBits Fin.elim0 == some 0

end Example
