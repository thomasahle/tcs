import DetANN.Lookup
import DetANN.Choose

/-!
Physical tables for the batch, sketch and radius indices. The result
of each tabulation is a data type containing a vector. Lookup is a
separate operation. In particular the compiler may not eta-expand a
constructor into a function which reruns tabulation at every lookup.
-/
namespace DetANN.Blocks

variable {a b : ℕ} {Y : Type}

structure Table (a : ℕ) (Y : Type) where
  data : Vector Y a

def Table.read (v : Table a Y) (i : Fin a) := v.data.get i

instance : CoeFun (Table a Y) (fun _ => Fin a → Y) := ⟨Table.read⟩

def cache (f : Fin a → Y) : Table a Y := ⟨Vector.ofFn f⟩

theorem cache_eq (f : Fin a → Y) : (cache f).read = f :=
  Lookup.get_as_fn _

structure PairTable (a b : ℕ) (Y : Type) where
  data : Vector Y (a*b)

def PairTable.read (v : PairTable a b Y) (i : Fin a × Fin b) :=
  v.data.get (finProdFinEquiv i)

instance : CoeFun (PairTable a b Y) (fun _ => Fin a × Fin b → Y) := ⟨PairTable.read⟩

def cachePair (f : Fin a × Fin b → Y) : PairTable a b Y :=
  ⟨Vector.ofFn fun i => f (finProdFinEquiv.symm i)⟩

theorem cachePair_eq (f : Fin a × Fin b → Y) : (cachePair f).read = f := by
  funext i
  simp only [PairTable.read,cachePair,Lookup.get_fn,Equiv.symm_apply_apply]

def readGrid (v : Table a (Table b Y)) (i : Fin a) := (v i).read

theorem readGrid_cache (f : Fin a → Table b Y) :
    readGrid (cache f) = fun i => (f i).read := by
  unfold readGrid
  rw [cache_eq]

/-- Record all greedy decisions once before filling the output table. -/
def chooseTable (z : Y) (values : List Y)
    (score : Finset (Fin a × Fin b) → (Fin a × Fin b → Y) → ℚ)
    (order : List (Fin a × Fin b)) : PairTable a b Y :=
  let fixed := decisions z values score order
  cachePair (assigned z fixed)

theorem chooseTable_eq (z : Y) (values : List Y)
    (score : Finset (Fin a × Fin b) → (Fin a × Fin b → Y) → ℚ)
    (order : List (Fin a × Fin b)) :
    (chooseTable z values score order).read = chooseAll z values score order := by
  rw [chooseTable,cachePair_eq]
  rfl

end DetANN.Blocks
