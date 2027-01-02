import DetANN.Packed

/-!
Explicit lists for both kinds of recursive edge. The order is fixed
by the two natural coordinates. A direct slot comes first.
-/
open Finset
namespace DetANN.Lookup

variable {m n : ℕ} {X : Type*}

def pairs (m n : ℕ) : List (Slot m n) :=
  (List.ofFn fun i : Fin m => List.ofFn fun j : Fin n => (i,j)).flatten

def choices (m n : ℕ) : List (Option (Slot m n)) :=
  none :: (pairs m n).map some

theorem mem_pairs (i : Slot m n) : i ∈ pairs m n := by
  rcases i with ⟨i,j⟩
  simp [pairs,List.mem_flatten]

theorem mem_choices (i : Option (Slot m n)) : i ∈ choices m n := by
  cases i <;> simp [choices,mem_pairs]

theorem length_pairs (m n : ℕ) : (pairs m n).length = m*n := by
  simp [pairs,List.length_flatten,List.map_ofFn,Function.comp_def]

theorem length_choices (m n : ℕ) : (choices m n).length = m*n+1 := by
  simp [choices,length_pairs]

theorem sum_pairs (f : Slot m n → ℕ) : ((pairs m n).map f).sum = ∑ i, f i := by
  simp only [pairs,List.map_flatten,List.sum_flatten,List.map_ofFn,Function.comp_def,
    List.sum_ofFn,Fintype.sum_prod_type]

theorem sum_choices (f : Option (Slot m n) → ℕ) :
    ((choices m n).map f).sum = ∑ i, f i := by
  simp only [choices,List.map_cons,List.map_map,List.sum_cons,sum_pairs,Fintype.sum_option]
  rfl

theorem length_flat (l : List X) {Y : Type*} (v : X → List Y) :
    (l.flatMap v).length = (l.map (fun i => (v i).length)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

end DetANN.Lookup
