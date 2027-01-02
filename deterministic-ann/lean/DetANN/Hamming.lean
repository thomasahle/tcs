import DetANN.Search

/-!
A finite Hamming search theorem with explicit depth and branching bounds.
The answer is the closest tested point, with ties broken by index order.
The data structure and traversal do not take a target distance as input.
-/
noncomputable section
open Real Finset
open scoped Classical
namespace DetANN

variable {X : Type*}

def minimizers (f : X → ℕ) (S : Finset X) : Finset X :=
  S.filter (fun x => ∀ y ∈ S, f x ≤ f y)

theorem minimizers_nonempty (f : X → ℕ) {S : Finset X} (h : S.Nonempty) :
    (minimizers f S).Nonempty := by
  obtain ⟨x,hx,he⟩ := S.exists_min_image f h
  exact ⟨x,mem_filter.mpr ⟨hx,he⟩⟩

def best [LinearOrder X] (f : X → ℕ) (S : Finset X) : Option X :=
  if h : S.Nonempty then some ((minimizers f S).min' (minimizers_nonempty f h)) else none

theorem best_spec [LinearOrder X] (f : X → ℕ) {S : Finset X} (h : S.Nonempty) :
    ∃ x ∈ S, best f S = some x ∧ ∀ y ∈ S, f x ≤ f y := by
  have hh := min'_mem (minimizers f S) (minimizers_nonempty f h)
  obtain ⟨hx,he⟩ := mem_filter.mp hh
  exact ⟨_,hx,dif_pos h,he⟩

def depth (n : ℕ) (rate : ℝ) : ℕ := ⌊log n / -log rate⌋₊ + 1

theorem depth_ok {rate : ℝ} (n : ℕ) (hp : 0 < rate) (hs : rate < 1) :
    (n:ℝ) * rate ^ depth n rate < 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hh : log n / -log rate < depth n rate := by
    simpa [depth] using Nat.lt_floor_add_one (log n / -log rate)
  rw [div_lt_iff₀ (neg_pos.mpr (log_neg hp hs))] at hh
  rw [← log_lt_log_iff (by positivity) zero_lt_one, log_one,
    log_mul hn'.ne' (pow_pos hp _).ne', log_pow]
  linarith

namespace Scale

variable {n D B l : ℕ} {σ c : ℝ} {s : Scale}

def Tree.answer (t : s.Tree B 1 (Fin D) (Fin n)) (P : Fin n → Fin D → Bool)
    (q : Fin D → Bool) : Option (Fin n) :=
  best (fun x => hamming (P x) q) (t.probe (embed q))

structure HammingIndex (P : Fin n → Fin D → Bool) (c : ℝ) (l F C : ℕ)
    (t : s.Tree B 1 (Fin D) (Fin n)) : Prop where
  construction : ∃ w, Tree.Assembled (fun i => embed (P i)) l univ t w ∧
    w ≤ n * allowance l (radiusBranch B D 1) s.dataBranch F C
  storage : t.records ≤ n * allowance l (radiusBranch B D 1) s.dataBranch F C
  visits (q : Fin D → Bool) :
    t.work (embed q) ≤ allowance l (radiusBranch B D 1) s.queryBranch F C
  correct (q : Fin D → Bool) : ∃ a ∈ t.probe (embed q), t.answer P q = some a ∧
    ∀ x, (hamming (P a) q:ℝ) ≤ c * hamming (P x) q

theorem hamming_of_handles (P : Fin n → Fin D → Bool) (hn : 0 < n)
    {F C : ℕ} {t : s.Tree B 1 (Fin D) (Fin n)}
    (ht : t.Handles (fun i => embed (P i)) univ c l F C) : HammingIndex P c l F C t := by
  constructor
  · simpa only [Finset.card_univ, Fintype.card_fin] using ht.construction
  · simpa using ht.storage
  · intro q
    simpa using ht.visits _ (boolean_grid q)
  · intro q
    have hu (x : Fin n) : ∃ y ∈ t.probe (embed q),
        (hamming (P y) q:ℝ) ≤ c * hamming (P x) q := by
      obtain ⟨y,hy,hd⟩ := ht.near _ (boolean_grid q) (hamming (P x) q) x
        (mem_univ _) (hamming_eq_sqn _ _).symm.le
      exact ⟨y,hy,(hamming_eq_sqn _ _).le.trans hd⟩
    obtain ⟨j,hj,_⟩ := hu ⟨0,hn⟩
    obtain ⟨a,ha,he,hm⟩ := best_spec (fun i => hamming (P i) q)
      (show (t.probe (embed q)).Nonempty from ⟨j,hj⟩)
    refine ⟨a,ha,he,fun x => ?_⟩
    obtain ⟨y,hy,hd⟩ := hu x
    exact (Nat.cast_le.mpr (hm y hy)).trans hd

theorem hamming_tree (P : Fin n → Fin D → Bool) (hn : 0 < n)
    (hs : s.TreeParams D 1 B l σ c) (F C : ℕ)
    (hF : (n:ℝ)*s.shrink^F < 1) (hC : (D:ℝ) * radiusRatio s.τ ^ C < 1) :
    ∃ t : s.Tree B 1 (Fin D) (Fin n), HammingIndex P c l F C t := by
  let v : Fin n → Vec (Fin D) := fun x => embed (P x)
  let p : Vec (Fin D) := fun _ => 1/2
  have h : OnSphere v univ p (D/4) := by
    intro x _
    simpa [v,p] using boolean_sphere (P x)
  have hc : s.TreeParams (Fintype.card (Fin D)) 1 B l σ c := by simpa
  obtain ⟨t,ht⟩ := sphere_tree v hc (fun i => boolean_grid (P i)) univ p (D/4) h F C
    (by simpa using hF) (by linarith)
  exact ⟨t,hamming_of_handles P hn ht⟩

/-- All grid queries in Hamming space, with both depth budgets instantiated. -/
theorem hamming_index (P : Fin n → Fin D → Bool) (hn : 0 < n)
    (hs : s.TreeParams D 1 B l σ c) (hτ : 0 < s.τ) :
    ∃ t : s.Tree B 1 (Fin D) (Fin n),
      HammingIndex P c l (depth n s.shrink) (depth D (radiusRatio s.τ)) t := by
  exact hamming_tree P hn hs _ _ (depth_ok n hs.level.cap.shrink hs.shrink)
    (depth_ok D (radiusRatio_pos hτ.le hs.tol) (by
      unfold radiusRatio
      exact sub_lt_self _ (by positivity)))

theorem HammingIndex.promised {P : Fin n → Fin D → Bool} {F C : ℕ}
    {t : s.Tree B 1 (Fin D) (Fin n)} (ht : HammingIndex P c l F C t)
    (hc : 0 ≤ c) (q : Fin D → Bool) (r : ℝ)
    (h : ∃ x, (hamming (P x) q:ℝ) ≤ r) :
    ∃ y, t.answer P q = some y ∧ (hamming (P y) q:ℝ) ≤ c*r := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨a,_,ha,hb⟩ := ht.correct q
  exact ⟨a,ha,(hb x).trans (mul_le_mul_of_nonneg_left hx hc)⟩

end Scale
end DetANN
