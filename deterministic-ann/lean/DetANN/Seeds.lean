import DetANN.Choose

/-!
For a fixed data set, expected bounds for each query give a small
collection of seeds for all queries. The greedy selector below needs
a table of the queries and seeds. Its existence and its running time
are distinct issues in a deterministic construction.
-/
open Finset
namespace DetANN.Seeds

variable {Ω Q : Type*}

def missed (hit : Ω → Q → Bool) (X : Finset Q) (w : Ω) :=
  X.filter fun q => hit w q = false

def best (a : Ω) (order : List Ω) (hit : Ω → Q → Bool) (X : Finset Q) :=
  chooseValue a order fun w => ((missed hit X w).card : ℚ)

/-- Each step minimizes the number of unserved queries on the remaining list. -/
def greedy (a : Ω) (order : List Ω) (hit : Ω → Q → Bool) :
    ℕ → Finset Q → List Ω
  | 0, _ => []
  | k+1, X =>
    if X.Nonempty then
      let w := best a order hit X
      w :: greedy a order hit k (missed hit X w)
    else []

variable {a : Ω} {order : List Ω} {hit : Ω → Q → Bool} {X : Finset Q}
  [Fintype Ω] [Nonempty Ω]

theorem half (hall : ∀ w, w ∈ order)
    (h : ∀ q ∈ X, mass (fun w => hit w q = false) ≤ 1/2) :
    2*(missed hit X (best a order hit X)).card ≤ X.card := by
  let f (w : Ω) (q : Q) := mark (hit w q = false)
  obtain ⟨w,hw⟩ := exists_le_mean (fun w => (∑ q ∈ X, f w q))
  rw [mean_sum] at hw
  have hh : (∑ q ∈ X, mean (fun w => f w q)) ≤ ∑ _q ∈ X, (1/2:ℝ) :=
    sum_le_sum fun q hq => h q hq
  have he : (∑ q ∈ X, f w q) = ((missed hit X w).card:ℝ) := by
    calc
      _ = ∑ _q ∈ missed hit X w, (1:ℝ) := by
        rw [missed,sum_filter]
        apply sum_congr rfl
        intro q _
        cases hs : hit w q <;> simp [f,hs]
      _ = _ := by simp
  have hb : (missed hit X (best a order hit X)).card ≤ (missed hit X w).card := by
    exact_mod_cast chooseValue_le a order hall (fun u => ((missed hit X u).card : ℚ)) w
  rw [sum_const,nsmul_eq_mul] at hh
  have hm : (2:ℝ)*(missed hit X w).card ≤ X.card := by linarith
  exact (Nat.mul_le_mul_left 2 hb).trans (by exact_mod_cast hm)

/-- Every returned seed serves some query, so a seed exceeding the build
or space budget will never be stored. -/
structure Covers (hit : Ω → Q → Bool) (X : Finset Q) (L : List Ω) (k : ℕ) : Prop where
  length : L.length ≤ k
  used : ∀ w ∈ L, ∃ q ∈ X, hit w q = true
  serves : ∀ q ∈ X, ∃ w ∈ L, hit w q = true

theorem cover (a : Ω) (hall : ∀ w, w ∈ order)
    (h : ∀ q ∈ X, mass (fun w => hit w q = false) ≤ 1/2)
    {k : ℕ} (hk : X.card < 2^k) :
    Covers hit X (greedy a order hit k X) k := by
  induction k generalizing X with
  | zero =>
    have he : X = ∅ := by simpa using hk
    subst X
    exact ⟨le_rfl,by simp [greedy],by simp⟩
  | succ k ih =>
    rw [greedy]
    split
    next hx =>
      let w := best a order hit X
      let Y := missed hit X w
      have hy : 2*Y.card ≤ X.card := half hall h
      rw [pow_succ] at hk
      have hs : Y ⊆ X := filter_subset _ _
      have ht : Covers hit Y (greedy a order hit k Y) k :=
        ih (fun q hq => h q (hs hq)) (by omega)
      refine ⟨Nat.succ_le_succ ht.length,?_,?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with he | hu
        · subst u
          obtain ⟨q,hq,hq'⟩ := exists_mem_notMem_of_card_lt_card
            (show Y.card < X.card from by have := card_pos.mpr hx; omega)
          refine ⟨q,hq,?_⟩
          exact Bool.eq_true_of_not_eq_false fun hqf => hq' (mem_filter.mpr ⟨hq,hqf⟩)
        · obtain ⟨q,hq,huq⟩ := ht.used u hu
          exact ⟨q,hs hq,huq⟩
      · intro q hq
        cases hh : hit w q with
        | true => exact ⟨w,List.mem_cons_self,hh⟩
        | false =>
          obtain ⟨u,hu,huq⟩ := ht.serves q (mem_filter.mpr ⟨hq,hh⟩)
          exact ⟨u,List.mem_cons_of_mem _ hu,huq⟩
    next hx =>
      rw [not_nonempty_iff_eq_empty.mp hx]
      exact ⟨Nat.zero_le _,by simp,by simp⟩

/-- A seed can contain both the preprocessing tape and the query tape.
The same query tape may be reused on different inputs. -/
structure Work (Ω Q : Type*) where
  build : Ω → ℕ
  space : Ω → ℕ
  time : Ω → Q → ℕ

variable {B S T : ℕ} {W : Work Ω Q}

def fits (W : Work Ω Q) (B S T : ℕ) (w : Ω) (q : Q) : Bool :=
  decide (W.build w ≤ 6*B ∧ W.space w ≤ 6*S ∧ W.time w q ≤ 6*T)

omit [Nonempty Ω] in
theorem sixth {g : Ω → ℕ} {A : ℕ} (hA : 0 < A)
    (hg : mean (fun w => (g w : ℝ)) ≤ A) :
    mass (fun w => 6*A < g w) ≤ 1/6 := by
  have hp : (0:ℝ) < A := by exact_mod_cast hA
  have h := markov (f := fun w => (g w:ℝ)) (fun w => Nat.cast_nonneg _)
    (P := fun w => 6*A < g w) (b := 6*(A:ℝ)) (fun w hw => by
      change 6*(A:ℝ) ≤ (g w:ℝ)
      exact_mod_cast hw.le)
  exact (mul_le_mul_iff_right₀ hp).mp (by linarith)

omit [Nonempty Ω] in
theorem union_two (P R : Ω → Prop) :
    mass (fun w => P w ∨ R w) ≤ mass P + mass R := by
  unfold mass
  rw [← mean_add]
  apply mean_mono
  intro w
  by_cases hp : P w
  · simp [hp,mark_nonneg]
  · simp [hp]

omit [Nonempty Ω] in
theorem fails (hB : 0 < B) (hS : 0 < S) (hT : 0 < T)
    (hb : mean (fun w => (W.build w:ℝ)) ≤ B)
    (hs : mean (fun w => (W.space w:ℝ)) ≤ S)
    {q : Q} (ht : mean (fun w => (W.time w q:ℝ)) ≤ T) :
    mass (fun w => fits W B S T w q = false) ≤ 1/2 := by
  let L (w : Ω) := 6*B < W.build w
  let M (w : Ω) := 6*S < W.space w
  let R (w : Ω) := 6*T < W.time w q
  have h₁ : mass L ≤ 1/6 := sixth hB hb
  have h₂ : mass M ≤ 1/6 := sixth hS hs
  have h₃ : mass R ≤ 1/6 := sixth (g := fun w => W.time w q) hT ht
  apply le_trans _ (show mass (fun w => L w ∨ M w ∨ R w) ≤ 1/2 from by
    linarith [union_two L (fun w => M w ∨ R w),union_two M R])
  apply mass_mono
  intro w hw
  simp only [fits,decide_eq_false_iff_not] at hw
  unfold L M R
  omega

/-- D+1 seeds cover any set of Boolean queries under three separate
expectation bounds. Only the finite table of costs is needed to pick
the seeds. Finding that table can be expensive. -/
theorem boolean {D : ℕ} {W : Work Ω (Fin D → Bool)} {X : Finset (Fin D → Bool)}
    (a : Ω) (hall : ∀ w, w ∈ order) (hB : 0 < B) (hS : 0 < S) (hT : 0 < T)
    (hb : mean (fun w => (W.build w:ℝ)) ≤ B)
    (hs : mean (fun w => (W.space w:ℝ)) ≤ S)
    (ht : ∀ q ∈ X, mean (fun w => (W.time w q:ℝ)) ≤ T) :
    let L := greedy a order (fits W B S T) (D+1) X
    L.length ≤ D+1 ∧
    (∀ w ∈ L, W.build w ≤ 6*B ∧ W.space w ≤ 6*S) ∧
    ∀ q ∈ X, ∃ w ∈ L, W.time w q ≤ 6*T := by
  have hd : X.card ≤ 2^D := by simpa [Fintype.card_fun] using card_le_univ X
  have h : X.card < 2^(D+1) := by
    rw [pow_succ]
    have : 0 < (2:ℕ)^D := by positivity
    omega
  have hc := cover a hall (hit := fits W B S T)
    (fun q hq => fails hB hS hT hb hs (ht q hq)) h
  refine ⟨hc.length,?_,?_⟩
  · intro w hw
    obtain ⟨q,_,hfit⟩ := hc.used w hw
    simp only [fits,decide_eq_true_eq] at hfit
    exact ⟨hfit.1,hfit.2.1⟩
  · intro q hq
    obtain ⟨w,hw,hfit⟩ := hc.serves q hq
    simp only [fits,decide_eq_true_eq] at hfit
    exact ⟨w,hw,hfit.2.2⟩

end DetANN.Seeds
