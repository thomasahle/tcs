import DetANN.Packed

/-!
The walk enumerates precisely the candidate indices of the mathematical
tree. No duplicate elimination is required. The length bound counts all
copies, even when several visited leaves have the same point index.
-/
noncomputable section
open Finset
open scoped Classical
namespace DetANN

theorem mem_minimizers {I : Type*} {f : I → ℕ} {S : Finset I} {i : I} :
    i ∈ minimizers f S ↔ i ∈ S ∧ ∀ j ∈ S, f i ≤ f j := mem_filter

theorem fold_emit {I X : Type*} (f : I → List X → List X) (v : I → List X)
    (hf : ∀ i out, f i out = v i ++ out) (l : List I) (out : List X) :
    l.foldr f out = l.flatMap v ++ out := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.foldr_cons, hf, ih, List.flatMap_cons, List.append_assoc]

theorem length_collect {I X : Type*} [Fintype I] (v : I → List X) :
    (univ.toList.flatMap v).length = ∑ i, (v i).length := by
  have h (l : List I) : (l.flatMap v).length = (l.map (fun i => (v i).length)).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]
  rw [h, sum_map_toList]

namespace Scale.Tree
open Lookup

variable {s : Scale} {D B n : ℕ} {X : Type*}

def pack : s.Tree B 1 (Fin D) X → Packed D s.b s.maps s.draws X
  | .empty => .empty
  | .leaf i => .leaf i
  | .node tests rule rad sub =>
    .node tests.toList (s.compileGate rule)
      ((univ.toList.map (fun i => (Label.radius,pack (rad i)))) ++
       (univ.toList.map (fun i => (Label.size i,pack (sub i)))))

def trace (x : Fin D → Bool) : s.Tree B 1 (Fin D) X → List X
  | .empty => []
  | .leaf i => [i]
  | .node tests rule rad sub =>
    tests.toList ++ (univ.toList.flatMap (fun i => trace x (rad i))) ++
      (univ.toList.flatMap (fun i => if s.enter rule (embed x) i then trace x (sub i) else []))

theorem walk_pack (hb : 0 < s.b) (t : s.Tree B 1 (Fin D) X) (x : Fin D → Bool)
    (out : List X) : t.pack.walk x out = t.trace x ++ out := by
  induction t generalizing out with
  | empty => simp [pack,Packed.walk,trace]
  | leaf => simp [pack,Packed.walk,trace]
  | node tests rule rad sub ihr ihs =>
    rw [pack,Packed.walk,trace,List.foldr_append,List.foldr_map,List.foldr_map]
    simp only [Label.follow, if_true, s.compileGate_accept hb]
    rw [fold_emit _ (fun i => if s.enter rule (embed x) i then trace x (sub i) else []) (by
        intro i acc
        by_cases h : s.enter rule (embed x) i <;> simp [h,ihs])]
    rw [fold_emit _ _ ihr]
    simp only [List.append_assoc]

theorem mem_trace (t : s.Tree B 1 (Fin D) X) (x : Fin D → Bool) (a : X) :
    a ∈ t.trace x ↔ a ∈ t.probe (embed x) := by
  induction t with
  | empty => simp [trace,probe]
  | leaf => simp [trace,probe]
  | node tests rule rad sub ihr ihs =>
    rw [trace,mem_probe]
    simp only [List.mem_append, List.mem_flatMap, mem_toList, mem_univ, true_and,
      or_assoc, ihr]
    have he (i : Option s.Index) :
        a ∈ (if s.enter rule (embed x) i then trace x (sub i) else []) ↔
          s.enter rule (embed x) i ∧ a ∈ (sub i).probe (embed x) := by
      by_cases h : s.enter rule (embed x) i <;> simp [h,ihs]
    simp only [he]

theorem length_trace (t : s.Tree B 1 (Fin D) X) (x : Fin D → Bool) :
    (t.trace x).length ≤ t.work (embed x) := by
  induction t with
  | empty => simp [trace,work]
  | leaf => simp [trace,work]
  | node tests rule rad sub ihr ihs =>
    rw [trace,work,List.length_append,List.length_append, length_toList,
      length_collect, length_collect, sum_filter]
    refine add_le_add (add_le_add (by omega) (sum_le_sum (fun i _ => ihr i))) ?_
    apply sum_le_sum
    intro i _
    by_cases h : s.enter rule (embed x) i <;> simp [h,ihs]

theorem pack_candidates (hb : 0 < s.b) (t : s.Tree B 1 (Fin D) X) (x : Fin D → Bool) :
    t.pack.candidates x = t.trace x := by simp [Packed.candidates,walk_pack hb]

theorem score_order (P : Fin n → Fin D → Bool) (x : Fin D → Bool) (i j : Fin n)
    (hle : Packed.score P x i ≤ Packed.score P x j) :
    hamming (P i) x ≤ hamming (P j) x ∧
      (hamming (P i) x = hamming (P j) x → i ≤ j) := by
  unfold Packed.score at hle
  constructor
  · by_contra! h
    have hh := Nat.mul_le_mul_left (n+1)
      (show hamming (P j) x + 1 ≤ hamming (P i) x from h)
    rw [Nat.mul_add, Nat.mul_one] at hh
    omega
  · intro h
    rw [h] at hle
    exact Nat.le_of_add_le_add_left hle

theorem pack_answer (hb : 0 < s.b) (t : s.Tree B 1 (Fin D) (Fin n))
    (P : Fin n → Fin D → Bool) (x : Fin D → Bool) :
    t.pack.answer P x = t.answer P x := by
  rw [Packed.answer,pack_candidates hb,answer,best]
  split
  next h =>
    let f := fun i => hamming (P i) x
    let S := t.probe (embed x)
    let L := minimizers f S
    have hl : L.Nonempty := minimizers_nonempty f h
    have hm := mem_minimizers.mp (min'_mem L hl)
    have hm' := (t.mem_trace x _).mpr hm.1
    cases he : (t.trace x).argmin (Packed.score P x) with
    | none =>
      rw [List.argmin_eq_none.mp he] at hm'
      exact (List.not_mem_nil hm').elim
    | some i =>
      have hi : i ∈ (t.trace x).argmin (Packed.score P x) := he
      have hs := (t.mem_trace x i).mp (List.argmin_mem hi)
      have hd := score_order P x i (L.min' hl) (List.le_of_mem_argmin hm' hi)
      have hEq : f i = f (L.min' hl) := le_antisymm hd.1 (hm.2 i hs)
      have hi' : i ∈ L := mem_minimizers.mpr ⟨hs, fun j hj => hEq.le.trans (hm.2 j hj)⟩
      exact congrArg some (le_antisymm (hd.2 hEq) (min'_le _ _ hi'))
  next h =>
    apply List.argmin_eq_none.mpr
    by_contra! hn
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hn
    exact h ⟨i,(t.mem_trace x i).mp hi⟩

end Scale.Tree
end DetANN
