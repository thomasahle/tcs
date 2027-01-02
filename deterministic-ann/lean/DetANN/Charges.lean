import DetANN.Compile

/-!
One budget per occupied record or tested index pays for all signs,
lookup cells, edge slots and the local loops of the compiled search.
-/
open Finset
open scoped Classical
namespace DetANN

namespace Lookup

def slots (D B M T : ℕ) := Scale.radiusBranch B D 1 + (M*T+1)
def bits (D b M T : ℕ) := M*b*D + M*T*radix D ^ b

def localCharge (D B b M T : ℕ) :=
  1 + 2*(D+1) + bits D b M T + 4*slots D B M T + slots D B M T * (1+b*(D+1))

theorem storage_local (D B b M T l u : ℕ) (hu : u ≤ bits D b M T) :
    1+l+u+4*slots D B M T ≤ localCharge D B b M T * (l+1) := by
  have hh : 1 ≤ localCharge D B b M T := by unfold localCharge; omega
  have he := Nat.mul_le_mul_right l hh
  rw [Nat.mul_add,Nat.mul_one]
  unfold localCharge at *
  omega

theorem visits_local (D B b M T l : ℕ) :
    1+l*(2*(D+1))+slots D B M T*(1+b*(D+1)) ≤ localCharge D B b M T * (l+1) := by
  have hh : 2*(D+1) ≤ localCharge D B b M T := by unfold localCharge; omega
  have he := Nat.mul_le_mul_right l hh
  rw [mul_add (localCharge D B b M T) l, mul_one, mul_comm l]
  unfold localCharge at *
  omega

theorem localCharge_le {D B b M T Z : ℕ} (hZ : 2 ≤ Z) (hD : D ≤ Z)
    (hB : B ≤ Z) (hb : b ≤ Z) (hM : M ≤ Z) (hT : T ≤ Z) (hH : radix D ^ b ≤ Z) :
    1 + (D+1) + localCharge D B b M T ≤ Z^10 := by
  have hs : slots D B M T ≤ Z * (Z*4+1) + (Z*Z+1) := by
    unfold slots Scale.radiusBranch distCount
    norm_num
    gcongr
  have hh : bits D b M T ≤ Z*Z*Z + Z*Z*Z := by
    unfold bits
    gcongr
  unfold localCharge
  calc
    _ ≤ 1 + (Z+1) + (1 + 2*(Z+1) + (Z*Z*Z + Z*Z*Z) +
        4*(Z*(Z*4+1)+(Z*Z+1)) + (Z*(Z*4+1)+(Z*Z+1))*(1+Z*(Z+1))) := by gcongr
    _ ≤ _ := by
      obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hZ
      ring_nf
      omega

end Lookup

namespace Scale.Tree
open Lookup

variable {s : Scale} {D B : ℕ} {X : Type*}

theorem population_le {P : X → Vec (Fin D)} {S : Finset X} {l w : ℕ}
    {t : s.Tree B 1 (Fin D) X} (ha : Assembled P l S t w) : S.card ≤ w := by
  cases ha <;> simp
  omega

theorem cells_pack (t : s.Tree B 1 (Fin D) X) :
    t.pack.cells ≤ localCharge D B s.b s.maps s.draws * t.records := by
  induction t with
  | empty => simp [pack,Packed.cells,records]
  | leaf => simp [pack,Packed.cells,records,localCharge]; omega
  | node tests rule rad sub ihr ihs =>
    rw [records, mul_add, mul_add _ (tests.card + 1), mul_sum, mul_sum, pack,
      Packed.cells.eq_def]
    simp only [List.length_append, List.length_map, length_toList, card_univ,
      Fintype.card_fin, Fintype.card_option, Index, Fintype.card_prod,
      List.map_append, List.sum_append, List.map_map, sum_map_toList, Function.comp_apply]
    rw [← add_assoc]
    refine add_le_add (add_le_add ?_ (sum_le_sum (fun i _ => ihr i)))
      (sum_le_sum (fun i _ => ihs i))
    apply storage_local
    cases rule <;> simp [compileGate, bits]

theorem ticks_pack (hb : 0 < s.b) (t : s.Tree B 1 (Fin D) X) (x : Fin D → Bool) :
    t.pack.ticks x ≤ localCharge D B s.b s.maps s.draws * t.work (embed x) := by
  induction t with
  | empty => simp [pack,Packed.ticks,work]
  | leaf =>
    simp only [pack,Packed.ticks,work,mul_one]
    unfold localCharge
    omega
  | node tests rule rad sub ihr ihs =>
    rw [work, mul_add, mul_add _ (tests.card + 1), mul_sum, mul_sum, sum_filter,
      pack,Packed.ticks]
    simp only [List.length_append, List.length_map, length_toList, card_univ,
      Fintype.card_fin, Fintype.card_option, Index, Fintype.card_prod,
      List.map_append, List.sum_append, List.map_map, sum_map_toList, Function.comp_apply,
      Label.follow, if_true, s.compileGate_accept hb]
    rw [← add_assoc]
    refine add_le_add (add_le_add (visits_local _ _ _ _ _ _) (sum_le_sum (fun i _ => ihr i))) ?_
    apply sum_le_sum
    intro i _
    by_cases h : s.enter rule (embed x) i <;> simp [h,ihs]

end Scale.Tree
end DetANN
