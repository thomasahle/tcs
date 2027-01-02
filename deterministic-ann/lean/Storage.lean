import DetANN

/-!
Repeated reads of the stored arrays must not redo preprocessing.
The trace counts evaluations in the pinned Lean interpreter. It only
runs during the regression check and is separate from the proof library.
-/
open DetANN
namespace StorageTest

def buildCell (i : ℕ) : ℕ :=
  dbg_trace "build cell {i}"
  10+i

def readSeveral (f : Fin 3 → ℕ) : List ℕ := [f 0, f 2, f 0, f 1]

/--
info: build cell 0
build cell 1
build cell 2
---
info: [10, 12, 10, 11]
-/
#guard_msgs in
#eval readSeveral (Blocks.cache fun i => buildCell i.val)

/--
info: build cell 0
build cell 1
build cell 2
build cell 3
build cell 4
build cell 5
---
info: [10, 14, 10, 12]
-/
#guard_msgs in
#eval readSeveral (Blocks.cachePair (fun i : Fin 3 × Fin 2 => buildCell (2*i.1.val+i.2.val)) ∘
  (fun j => (j, 0)))

def testScore (s : Finset (Fin 1 × Fin 2)) (f : Fin 1 × Fin 2 → ℕ) : ℚ :=
  dbg_trace "trial at size {s.card}"
  (f (0,0) + f (0,1) : ℕ)

/--
info: trial at size 1
trial at size 1
trial at size 2
trial at size 2
---
info: [0, 0]
-/
#guard_msgs in
#eval ((Blocks.chooseTable 0 [0,1] testScore [(0,0),(0,1)]).data.toList)

end StorageTest
