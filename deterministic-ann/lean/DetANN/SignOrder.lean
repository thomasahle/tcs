import DetANN.Quadrature
import DetANN.Projection

/-!
The actual projection objective has order at most max(8,4p). This
bounds every conditional average in its greedy trace. The same
calculation treats the constant expectation in the tensor objective.
-/
noncomputable section
open Finset
namespace DetANN

variable {ι K M X I : Type*}

theorem order_quadCell [Fintype K] [Fintype ι] [DecidableEq ι]
    (get : K → ι → I) (p : Four ι) :
    Local 4 (fun v => quadCell p (fun k i => v (get k i))) := by
  have hh (a : Pair ι) : Local 2 (fun v => cell (fun k i => v (get k i)) a) := by
    unfold cell empirical
    apply Local.sub _ (.const _ _)
    apply Local.avg
    intro k
    exact (Local.one (get k a.1) bitSign).mul (Local.one (get k a.2) bitSign)
  exact (hh p.1).mul (hh p.2)

variable [Fintype ι] [Fintype K] [Fintype X]

theorem order_project (j : M) (k : K) (x : Vec ι) :
    Local 1 (fun v : Bits M K ι => project (asMaps M K ι v j) x k) := by
  unfold project ip
  apply Local.div
  apply Local.sum
  intro i
  exact (Local.one (j,k,i) bitSign).scale (x i)

theorem order_penalty (j : M) (p : ℕ) (δ : ℝ) (x y : Vec ι) :
    Local (4*p) (fun v : Bits M K ι => penalty p δ x y (asMaps M K ι v j)) := by
  have hh : Local 2 (fun v : Bits M K ι => ipError x y (asMaps M K ι v j)) := by
    unfold ipError ip
    apply Local.sub _ (.const _ _)
    apply Local.sum
    intro k
    exact (order_project j k x).mul (order_project j k y)
  simpa only [show 2*(2*p) = 4*p by omega] using (hh.pow (2*p)).div ((δ^2)^p)

theorem order_data (j : M) (p : ℕ) (δ : ℝ) (x : X → Vec ι) :
    Local (4*p) (fun v : Bits M K ι => dataCost p δ x (asMaps M K ι v j)) := by
  unfold dataCost
  apply Local.add
  · apply Local.avg
    exact fun i => order_penalty j p δ (x i) (x i)
  · apply Local.avg
    intro i
    apply Local.avg
    exact fun l => order_penalty j p δ (x i) (x l)

variable [Fintype M] [DecidableEq ι] [DecidableEq K]

theorem order_tensor :
    Local 8 (fun v : Bits M K ι => tensorCost (asMaps M K ι v)) := by
  have hh (p : Four ι) : Local 4 (fun v : Bits M K ι => fluctuation (asMaps M K ι v) p) := by
    unfold fluctuation empirical
    apply Local.sub _ (.const _ _)
    apply Local.avg
    exact fun j => order_quadCell (fun (k : K) i => (j,k,i)) p
  unfold tensorCost sqn ip
  apply Local.sum
  exact fun p => (hh p).mul (hh p)

def signOrder (p : ℕ) := max 8 (4*p)

theorem order_potential (p : ℕ) (δ ε : ℝ) (x : X → Vec ι) :
    Local (signOrder p) (potential p δ ε x ∘ asMaps M K ι) := by
  unfold Function.comp potential
  apply Local.add
  · exact (order_tensor.div _).mono (le_max_left _ _)
  · apply Local.div
    apply Local.sum
    exact fun j => (order_data j p δ x).mono (le_max_right _ _)

theorem tensor_reference (p : Four ι) (l : List (K × ι)) (hl : ∀ i, i ∈ l) :
    mean (quadCell (K := K) p) =
      quad l 4 (fun v => quadCell p (fun k i => v (k,i))) := by
  rw [(order_quadCell (fun k i => (k,i)) p).quad_eq l hl]
  exact (mean_equiv (Equiv.curry K ι Bool) (quadCell p)).symm

theorem projection_average [DecidableEq M] (p : ℕ) (δ ε : ℝ) (x : X → Vec ι)
    (l : List (M × K × ι)) (hl : ∀ i, i ∈ l) (s : Finset (M × K × ι)) (v : Bits M K ι) :
    conditional (potential p δ ε x ∘ asMaps M K ι) s v =
      quad l (signOrder p) (fun y => potential p δ ε x
        (asMaps M K ι fun i => if i ∈ s then v i else y i)) :=
  (order_potential p δ ε x).conditional_eq l hl s v

end DetANN
