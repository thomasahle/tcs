import DetANN.Lookup

/-!
The stored index has finite arrays, edge labels and point indices.
Its depth-first walk threads an output list through the children,
so a repeated candidate need only be emitted once per occurrence.
-/
open Finset
namespace DetANN.Lookup

inductive Label (M T : ℕ) where
  | radius
  | size (i : Option (Slot M T))

variable {D b M T n : ℕ} {X : Type*}

def Label.follow (g : Gate D b M T) (x : Fin D → Bool) : Label M T → Bool
  | .radius => true
  | .size i => g.accept x i

inductive Packed (D b M T : ℕ) (X : Type*) where
  | empty
  | leaf (a : X)
  | node (tests : List X) (gate : Gate D b M T)
      (children : List (Label M T × Packed D b M T X))

namespace Packed

def walk (x : Fin D → Bool) : Packed D b M T X → List X → List X
  | .empty, acc => acc
  | .leaf i, acc => i :: acc
  | .node tests g children, acc =>
    tests ++ children.foldr (fun edge tail =>
      if edge.1.follow g x then walk x edge.2 tail else tail) acc
termination_by t _ => sizeOf t
decreasing_by
  have h := List.sizeOf_lt_of_mem (show edge ∈ children by assumption)
  cases edge
  simp at h ⊢
  omega

def candidates (t : Packed D b M T X) (x : Fin D → Bool) := t.walk x []

def score (P : Fin n → Fin D → Bool) (x : Fin D → Bool) (i : Fin n) : ℕ :=
  (n+1)*hamming (P i) x + i.val

def answer (t : Packed D b M T (Fin n)) (P : Fin n → Fin D → Bool)
    (x : Fin D → Bool) : Option (Fin n) := (t.candidates x).argmin (score P x)

/-- Charge a bit for each sign and table entry, a cell for the tag and
each test index, and four per child slot for the two tags, map and draw.
Vacant slots are included. -/
def cells : Packed D b M T X → ℕ
  | .empty => 0
  | .leaf _ => 1
  | .node tests g children =>
    1 + tests.length + (match g with
      | .direct => 0
      | .caps _ _ => M*b*D + M*T*radix D ^ b) + 4*children.length +
      (children.map (fun edge => cells edge.2)).sum
termination_by t => sizeOf t
decreasing_by
  have h := List.sizeOf_lt_of_mem (show edge ∈ children by assumption)
  cases edge
  simp at h ⊢
  omega

/-- Charge one header per visit, two D-bit distance evaluations in the total
per emitted index, and a full key computation for every inspected edge.
Empty slots and failed gates are included in the parent's charge. -/
def ticks (x : Fin D → Bool) : Packed D b M T X → ℕ
  | .empty => 0
  | .leaf _ => 1 + 2*(D+1)
  | .node tests g children =>
    1 + tests.length * (2*(D+1)) + children.length * (1+b*(D+1)) +
      (children.map (fun edge =>
        if edge.1.follow g x then ticks x edge.2 else 0)).sum
termination_by t => sizeOf t
decreasing_by
  have h := List.sizeOf_lt_of_mem (show edge ∈ children by assumption)
  cases edge
  simp at h ⊢
  omega

end Packed
end DetANN.Lookup
