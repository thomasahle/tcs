import DetANN.BlockDepth
import DetANN.Tables
import DetANN.Algorithm

/-!
Pack a tree of equal-size restrictions above the small Hamming
index. Cache a finite function by tabulating it in a vector. Every
batch sends one copy of each bit to a child.
-/
open DetANN.Rational
namespace DetANN.Blocks

variable {n p s k : ℕ}

def productList (a b : ℕ) : List (Fin a × Fin b) :=
  List.ofFn (finProdFinEquiv (m := a) (n := b)).symm

theorem productList_all {a b : ℕ} (x : Fin a × Fin b) : x ∈ productList a b :=
  List.mem_ofFn.mpr ⟨finProdFinEquiv x,Equiv.symm_apply_apply _ _⟩

theorem productList_unique (a b : ℕ) : (productList a b).Nodup :=
  List.nodup_ofFn.mpr (Equiv.injective _)

theorem productList_finset (a b : ℕ) : (productList a b).toFinset = Finset.univ := by
  ext i
  simp [productList_all]

def chart (s : ℕ) : Row s × Col s ≃ Fin (2^s) :=
  finProdFinEquiv.trans (finCongr (dimension s))

def rows (x : Fin (2^s) → Bool) : Row s × Col s → Bool := x ∘ chart s

theorem rows_dist (x q : Fin (2^s) → Bool) : hamming (rows x) (rows q) = hamming x q :=
  Equiv.sum_comp (chart s) (fun i => if x i = q i then 0 else 1)

abbrev Grouped (n s : ℕ) := Fin n → Row s × Col s → Bool
abbrev Shifts (p s : ℕ) := PairTable (2^nextDim s) (batches p) (Col s)

def partition (p : ℕ) (P : Grouped n s) : Shifts p s :=
  chooseTable 0 (List.finRange (width s)) (score P (multiplier p s))
    (productList (2^nextDim s) (batches p))

theorem partition_score (p : ℕ) (P : Grouped n s) :
    score P (multiplier p s) Finset.univ (partition p P) ≤
      (Fintype.card (Test (Batch p) (Col s) (Fin n)):ℚ) := by
  rw [partition,chooseTable_eq]
  exact score_bound _ _ (fun j => List.mem_finRange j) productList_all

inductive Wide (n p : ℕ) : ℕ → Type where
  | leaf {s : ℕ} (P : Words n (2^s)) (i : Data n (2^s)) : Wide n p s
  | layer {s : ℕ} (P : Grouped n s) (h : Shifts p s)
      (child : Slot p s → Wide n p (nextDim s)) : Wide n p s

def sub (P : Grouped n s) (h : Shifts p s) (i : Slot p s) : Words n (2^nextDim s) :=
  fun x => restrict h i (P x)

/-- Use the Hamming index once the dyadic dimension is ≤ N^192.
The zero-fuel case is also exact up to the leaf approximation. -/
def make (p : ℕ) (a g : ℕ) : ℕ → {s : ℕ} → Words n (2^s) → Wide n p s
  | 0, _, P => .leaf P (assemble a g P)
  | k+1, s, P =>
    if s ≤ 192*p then .leaf P (assemble a g P) else
    let G := fun x => rows (P x)
    let h := partition p G
    .layer G h (cachePair fun j =>
      let Q := sub G h j
      make p a g k (readGrid (cache fun x => cache (Q x))))

namespace Wide

def answer (fallback : Fin n) : {s : ℕ} → Wide n p s → (Fin (2^s) → Bool) → Fin n
  | _, .leaf P i, q => (i.answer P q).getD fallback
  | s, .layer P h child, q =>
    let z := rows q
    combine P h z fallback
      (fun j => answer fallback (child j) (cache (restrict h j z)))
      (productList (batches p) (width s)) (height p s)

/-- Per layer, charge data bits, shifts, headers and child slots. -/
def cells : {s : ℕ} → Wide n p s → ℕ
  | s, .leaf _ i => n*(2^s+1) + i.tree.cells
  | s, .layer _ _ child =>
    n*(2^s+1) + 2^nextDim s*batches p + 1 + batches p * width s +
      ∑ j, cells (child j)

/-- Charge every restricted query vector, both comparisons per vote,
and list operations at every tournament level. -/
def ticks : {s : ℕ} → Wide n p s → (Fin (2^s) → Bool) → ℕ
  | _, .leaf _ i, q => i.tree.ticks q
  | s, .layer _ h child, q =>
    let l := productList (batches p) (width s)
    (l.length + votes (height p s) l) * (4*(2^nextDim s+1)) +
      ∑ j, ticks (child j) (restrict h j (rows q))

end Wide
end DetANN.Blocks
