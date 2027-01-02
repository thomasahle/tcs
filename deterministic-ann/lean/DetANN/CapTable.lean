import DetANN.Deletion
import DetANN.Tradeoff
import DetANN.Budget

/-!
One complete cap table. There is no probabilistic or geometric existence
assumption about the filters. The hypotheses constrain only the data pair
count, the input directions and the numerical sizes of the finite tables.
-/

noncomputable section
open Real Finset
open scoped Classical
namespace DetANN

def loss (k : ℕ) (u ξ r : ℝ) :=
  exp (-((k:ℝ) * u^2 / (2*(1+k * ξ)))) / (r ^ k / 2)

def lowerHit (M : ℝ) := exp (-(M^2/2)-4*M-2)

variable {ι J X V : Type*} [Fintype ι] [Fintype J] [Fintype X] [Fintype V]

def liveHit (G : J → Vec ι) (x : X → Vec ι) (u r : ℝ)
    (d : Vec ι) (v : ℝ) (s : J) : Prop :=
  hit G d v s ∧ ¬ deleted G x u r s

theorem live_upper {G : J → Vec ι} (hg : Upper G) (x : X → Vec ι)
    (u r : ℝ) {d : Vec ι} (hd : sqn d = 1) {v : ℝ} (hv : 0 ≤ v) :
    mass (liveHit G x u r d v) ≤ exp (-(v^2/2)) :=
  (mass_mono (Q := hit G d v) (fun _ h => h.1)).trans (upper_cap hg hd hv)

/-- Finite hypotheses sufficient for the two-sided table construction. -/
structure CapParams (J k H T ku kq : ℕ) (u a γ ξ r C M p L : ℝ) : Prop where
  copies : 0 < J
  tuple : 0 < k
  u_pos : 0 < u
  corr_nonneg : 0 ≤ a
  corr_lt : a < 1
  ratio_lo : a ≤ γ
  ratio_hi : a*γ ≤ 1
  xi : 0 ≤ ξ
  shrink : 0 < r
  margin : 4 ≤ C
  margin' : 4 ≤ C*γ
  radius : 0 < M
  energy_le : (u+C)^2 * energy a γ ≤ M^2
  repeats : M^4 ≤ 4 * (J:ℝ)
  success : p ≤ lowerHit M - loss k u ξ r
  log_card : (H:ℝ) ≤ exp L
  log_one : 1 ≤ L
  draws : 8*L ≤ T*p
  updates : 4*T*exp (-(u^2/2)) + 8*L ≤ ku
  queries : 4*T*exp (-((γ*u)^2/2)) + 8*L ≤ kq

abbrev Tape (j : ℕ) (ι : Type*) := Fin j → ι → Bool

theorem cap_table_of_greedy [DecidableEq ι] [Nonempty X]
    {j k T ku kq : ℕ} {u a γ ξ r C M p L : ℝ}
    (params : CapParams j k (Fintype.card V) T ku kq u a γ ξ r C M p L)
    (d : V → Vec ι) (hd : ∀ i, sqn (d i) = 1)
    (x : X → Vec ι) (hx : ∀ i, sqn (x i) ≤ 1)
    (hs : (k:ℝ)^2 * pairs (corr x ξ) ≤ r^2/2) :
    let A := fun i => liveHit (centre (J := Fin j)) x u r (d i) u
    let B := fun i => liveHit (centre (J := Fin j)) x u r (d i) (γ*u)
    let R := fun i l => a ≤ ip (d i) (d l)
    ∀ s : Fin T → Tape j ι, Greedy (objective A B R ku kq) univ s →
      Selected A B R ku kq s ∧
      ∀ l, mass (fun i => liveHit centre x u r (x i) u (s l)) ≤ r := by
  intro A B R s hgreedy
  let G : Tape j ι → Vec ι := centre
  haveI : Nonempty (Fin j) := ⟨⟨0, params.copies⟩⟩
  haveI : Nonempty (Fin k) := ⟨⟨0, params.tuple⟩⟩
  have hg : Upper G := fun z => centre_mgf_le z
  have hD : mass (deleted G x u r) ≤ loss k u ξ r := by
    have hs' : (Fintype.card (Fin k):ℝ)^2 * pairs (corr x ξ) ≤ r^2/2 := by simpa using hs
    simpa [loss] using deletion hg hx params.xi params.u_pos.le params.shrink hs'
  have hj (i l : V) (hr : R i l) : p ≤ mass (fun z => A i z ∧ B l z) := by
    have hl := cap_pair (J := Fin j) (hd i) (hd l) params.corr_nonneg params.corr_lt
      params.ratio_lo params.ratio_hi hr params.u_pos.le params.margin params.margin'
      params.radius params.energy_le (by simpa using params.repeats)
    exact params.success.trans ((sub_le_sub hl hD).trans
      (mass_survives (hit G (d i) u) (hit G (d l) (γ*u)) (deleted G x u r)))
  have hp : p ≤ 1 := by
    have hn : 0 ≤ loss k u ξ r := (mass_nonneg _).trans hD
    have hl : lowerHit M ≤ 1 := by
      unfold lowerHit
      rw [exp_le_one_iff]
      nlinarith [params.radius]
    linarith [params.success]
  have hγ : 0 ≤ γ := params.corr_nonneg.trans params.ratio_lo
  have hm := objective_mean (T := Fin T) A B R ku kq hp hj
    (fun i => live_upper hg x u r (hd i) params.u_pos.le)
    (fun i => live_upper hg x u r (hd i) (mul_nonneg hγ params.u_pos.le))
  refine ⟨selected_of_lt (((greedy_bound hgreedy).trans hm).trans_lt ?_),
    fun l => survivor_load G x u params.shrink.le (s l)⟩
  simpa using budget_lt params.log_card params.log_one hp (exp_pos _).le (exp_pos _).le
    params.draws params.updates params.queries

theorem cap_table [DecidableEq ι] [Nonempty X]
    {j k T ku kq : ℕ} {u a γ ξ r C M p L : ℝ}
    (params : CapParams j k (Fintype.card V) T ku kq u a γ ξ r C M p L)
    (d : V → Vec ι) (hd : ∀ i, sqn (d i) = 1)
    (x : X → Vec ι) (hx : ∀ i, sqn (x i) ≤ 1)
    (hs : (k:ℝ)^2 * pairs (corr x ξ) ≤ r^2/2) :
    let A := fun i => liveHit (centre (J := Fin j)) x u r (d i) u
    let B := fun i => liveHit (centre (J := Fin j)) x u r (d i) (γ*u)
    let R := fun i l => a ≤ ip (d i) (d l)
    ∃ s : Fin T → Tape j ι, Greedy (objective A B R ku kq) univ s ∧
      Selected A B R ku kq s ∧
      ∀ l, mass (fun i => liveHit centre x u r (x i) u (s l)) ≤ r := by
  intro A B R
  obtain ⟨s,hg⟩ := exists_greedy (objective (T := Fin T) A B R ku kq) univ
  exact ⟨s,hg,cap_table_of_greedy params d hd x hx hs s hg⟩

end DetANN
