import DetANN.SketchDistance
import DetANN.LeafLimit

/-!
Numerical parameters for the parity sketch. A power of two N controls
the accuracy, the number of hash functions, and the range of D.
-/
open Real Finset DetANN.Blocks
namespace DetANN.Parity

def bins (p K : ℕ) := 8*K*size p
def repeats (p : ℕ) := 2^20*(size p)^6
def deviation (p : ℕ) : ℚ := 1/(16*(size p:ℚ)^2)
def multiplier (p : ℕ) : ℚ := deviation p / 16

abbrev Bin (p K : ℕ) := Fin (bins p K)
abbrev Rep (p : ℕ) := Fin (repeats p)

theorem repeats_pos (p : ℕ) : 0 < repeats p := by
  unfold repeats
  have := size_pos p
  positivity

instance rep_ne (p : ℕ) : NeZero (repeats p) := ⟨(repeats_pos p).ne'⟩

variable {p K k r n D : ℕ}

theorem bins_pos (p : ℕ) (hK : 0 < K) : 0 < bins p K := by
  unfold bins
  have := size_pos p
  positivity

theorem deviation_cast (p : ℕ) : (deviation p:ℝ) = 1/(16*(size p:ℝ)^2) := by
  simp [deviation]

theorem multiplier_cast (p : ℕ) : (multiplier p:ℝ) = (deviation p:ℝ)/16 := by
  simp [multiplier]

theorem log_count (hn : 0 < n) (hn' : n ≤ 2^size p) (hD : D ≤ 2^((size p)^2)) :
    log (Fintype.card (Test (Fin n) (Fin D))) < 128*(size p:ℝ)^2 := by
  have hs : (1:ℝ) ≤ size p := by exact_mod_cast size_pos p
  have hb : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hu : log (n:ℝ) ≤ (size p:ℝ) := by
    have hh := log_le_log (show (0:ℝ) < n by positivity)
      (by exact_mod_cast hn' : (n:ℝ) ≤ (2:ℝ)^size p)
    rw [log_pow] at hh
    exact hh.trans (mul_le_of_le_one_right (by positivity) hb)
  have hv : log ((D:ℝ)+1) ≤ 1+(size p:ℝ)^2 := by
    have hh : D+1 ≤ 2^((size p)^2+1) := by
      have := Nat.two_pow_pos ((size p)^2)
      rw [pow_succ]
      omega
    have hm := log_le_log (show (0:ℝ) < D+1 by positivity)
      (by exact_mod_cast hh : (D:ℝ)+1 ≤ (2:ℝ)^((size p)^2+1))
    rw [log_pow,Nat.cast_add,Nat.cast_one,Nat.cast_pow] at hm
    rw [add_comm (1:ℝ)]
    exact hm.trans (mul_le_of_le_one_right (by positivity) hb)
  simp only [Test,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one]
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  nlinarith

theorem numeric (hn : 0 < n) (hn' : n ≤ 2^size p) (hD : D ≤ 2^((size p)^2)) (hK : 0 < K) :
    Budget (Rep p) (Fin D) (Bin p K) (Fin n) (multiplier p) (deviation p) := by
  have hs : (1:ℝ) ≤ size p := by exact_mod_cast size_pos p
  have hp : (0:ℝ) < size p := by linarith
  constructor
  · rw [Fintype.card_fin]
    have hh : 1 ≤ K*size p := Nat.mul_pos hK (size_pos p)
    exact_mod_cast (show 2 ≤ bins p K by unfold bins; rw [mul_assoc]; omega)
  · rw [multiplier_cast,deviation_cast]
    positivity
  · rw [multiplier_cast,deviation_cast]
    field_simp
    nlinarith
  · rw [multiplier_cast]
    linarith
  · rw [Fintype.card_fin,repeats,multiplier_cast,deviation_cast]
    push_cast
    apply (log_count hn hn' hD).trans_le
    field_simp
    norm_num

theorem losses (hK : 0 < K) (p : ℕ) :
    (K:ℝ)^2 / bins p K + (deviation p:ℝ)*bins p K/2 ≤ 1/(size p:ℝ)*K ∧
    (K:ℝ)/bins p K + (deviation p:ℝ)/2 ≤ 1/(size p:ℝ) := by
  have hs : (1:ℝ) ≤ size p := by exact_mod_cast size_pos p
  have hp : (0:ℝ) < size p := by linarith
  rw [deviation_cast,bins]
  push_cast
  constructor <;> field_simp <;> nlinarith

theorem protect (hK : 0 < K) (P : Fin n → Fin D → Bool) (h : Rep p × Fin D → Bin p K)
    (hs : score P (multiplier p) univ h ≤ (Fintype.card (Test (Fin n) (Fin D)):ℚ))
    (hb : Budget (Rep p) (Fin D) (Bin p K) (Fin n) (multiplier p) (deviation p)) :
    Protected P h K (1/(size p:ℝ)) := by
  letI : Nonempty (Bin p K) := ⟨⟨0,bins_pos p hK⟩⟩
  constructor
  · intro x y
    apply le_trans _ (total_ge hs hb x y K)
    rw [Fintype.card_fin (n := bins p K)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith [(losses hK p).1]
  · intro x y hl i hi
    apply le_trans (touch_le hs hb x y i hi)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [Fintype.card_fin]
    exact (add_le_add_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr hl)
      (Nat.cast_nonneg _)) _).trans (losses hK p).2

def makeLabels (p K : ℕ) (hK : 0 < K) (P : Fin n → Fin D → Bool) :
    PairTable (repeats p) D (Bin p K) :=
  chooseTable ⟨0,bins_pos p hK⟩ (List.finRange (bins p K))
    (score P (multiplier p)) (productList (repeats p) D)

theorem makeLabels_spec (hK : 0 < K) (P : Fin n → Fin D → Bool)
    (hn : 0 < n) (hn' : n ≤ 2^size p) (hD : D ≤ 2^((size p)^2)) :
    Protected P (makeLabels p K hK P) K (1/(size p:ℝ)) := by
  letI : Nonempty (Bin p K) := ⟨⟨0,bins_pos p hK⟩⟩
  rw [makeLabels,chooseTable_eq]
  exact protect hK _ _ (score_bound _ _ _ (fun j => List.mem_finRange j) productList_all)
    (numeric hn hn' hD hK)

end DetANN.Parity
