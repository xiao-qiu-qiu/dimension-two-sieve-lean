import GridPropagation
import GridPacked

/-! Kernel-checkable certificates for one round of the two integer recurrences. -/

namespace TwoSieve.Grid.Rows
open MeasureTheory Packed

def qBound (l : ℕ → ℕ) (i : ℕ) : ℕ :=
  up (up (10^24) (l (2*i)-500000) + up (10^24) (l (2*(i+1))-500000)) 2

def upperBound (a : ℕ → ℕ) (i : ℕ) : ℕ := up (a i + a (i+1)) 2

/-- The last branch may be a bit identifying rows with separate trial proofs. -/
def checkMean (l a : ℕ → ℕ) (trialOK : ℕ → ℕ → Bool) (i t : ℕ) : Bool :=
  decide (upperBound a i ≤ t) ||
    (decide (500000 < l (2*i)) && decide (500000 < l (2*(i+1))) &&
      decide (qBound l i ≤ t)) || trialOK i t

def checkTop (l ub a lb f' : ℕ → ℕ) : Bool :=
  decide (0 < l 58000) &&
    (ub 29000 == 29000^2 * up (10^24) (l 58000)) &&
    (a 29000 == up (ub 29000) (29000*29000)) &&
    (lb 30000 == 30000^2*39404593960-10^10) &&
    (f' 30000 == lb 30000 / (30000*30000))

/-- The lower node `j` and upper node `i = j-1000` use the same cell mean. -/
def checkRow (l f ub a b lb f' : ℕ → ℕ) (trialOK : ℕ → ℕ → Bool) (j : ℕ) : Bool :=
  if j < 4000 then f j == 0
  else
    let i := j-1000
    decide (f j ≤ f (j+1)) &&
      (ub i == ub (i+1) - upperDebit f i) &&
      (a i == up (ub i) (i*i)) &&
      (lb j == lb (j+1) - (2*j+1)*b i) &&
      (f' j == lb j / (j*j)) &&
      checkMean l a trialOK i (b i)

def reuse (previous : ℕ → ℕ) (flag : ℕ → Bool) (i t : ℕ) : Bool :=
  decide (previous i ≤ t) || flag i

variable {μ : Measure ℝ} {l f ub a b lb f' : ℕ → ℕ} {trialOK : ℕ → ℕ → Bool}

theorem zero : LowerOK (fun _ => 0) := by
  intro i hi hie he
  exact (Nat.lt_irrefl 0 he).elim

private theorem mean_mono {i s t : ℕ} (h : MeanAt i s) (hst : s ≤ t) : MeanAt i t := by
  have hw : 0 ≤ (node (i+1)+1)^2 - (node i+1)^2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (by unfold node; positivity)
      (add_le_add_left (node_lt_next i).le 1) 2)
  exact le_trans h (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hst) (by norm_num)) hw)

theorem mean_sound (hm : Law μ)
    (hl : ∀ i, 3000 ≤ i → i ≤ 29000 → (l (2*i) : ℝ)/10^12 ≤ q μ (node i))
    (ha : UpperOK a) {i t : ℕ} (hi : 3000 ≤ i) (hi' : i < 29000)
    (ht : trialOK i t = true → MeanAt i t)
    (hc : checkMean l a trialOK i t = true) : MeanAt i t := by
  simp only [checkMean, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with (h | ⟨⟨hu, hv⟩, h⟩) | h
  · exact mean_mono (mean_upper ha hi hi') h
  · exact mean_mono (mean_q hm hi hu hv (hl i hi hi'.le) (hl (i+1) (by omega) hi')) h
  · exact ht h

theorem reuse_sound {previous : ℕ → ℕ} {flag : ℕ → Bool}
    (hp : MeanOK previous)
    (ht : ∀ i, 3000 ≤ i → i < 29000 → flag i = true → MeanAt i (b i))
    (i : ℕ) (hi : 3000 ≤ i) (he : i < 29000)
    (hc : reuse previous flag i (b i) = true) : MeanAt i (b i) := by
  simp only [reuse, Bool.or_eq_true, decide_eq_true_eq] at hc
  exact hc.elim (mean_mono (hp i hi he)) (ht i hi he)

theorem sound_both (hm : Law μ)
    (hl : ∀ i, 3000 ≤ i → i ≤ 29000 → (l (2*i) : ℝ)/10^12 ≤ q μ (node i))
    (ht : ∀ i, 3000 ≤ i → i < 29000 → trialOK i (b i) = true → MeanAt i (b i))
    (hTop : checkTop l ub a lb f' = true)
    (hRows : Certifies (checkRow l f ub a b lb f' trialOK) 0 30000)
    (hf : LowerOK f) : MeanOK b ∧ LowerOK f' := by
  simp only [checkTop, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hTop
  obtain ⟨⟨⟨⟨hpos, hub⟩, ha⟩, hlb⟩, hf'⟩ := hTop
  have hzero (j : ℕ) (hj : j < 4000) : f j = 0 := by
    simpa only [checkRow, ite_eq_left hj, beq_iff_eq] using hRows j (Nat.zero_le _) (by omega)
  have hrow (j : ℕ) (hj : 4000 ≤ j) (he : j < 30000) := by
    have hc := hRows j (Nat.zero_le _) he
    simp only [checkRow, ite_eq_right (not_lt.mpr hj), Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at hc
    exact hc
  have hcell (i : ℕ) (hi : 3000 ≤ i) (he : i < 29000) := by
    have hc := hrow (i+1000) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hc
    exact hc
  have hinit : upper 29 ≤ (up (10^24) (l 58000) : ℝ)/10^12 := by
    apply (hm.upper_le (by norm_num : (0 : ℝ) < 29)).trans
    apply reciprocal_up hpos
    rw [← show node 29000 = 29 by norm_num [node]]
    exact hl 29000 (by norm_num) le_rfl
  have haok : UpperOK a := by
    apply upper_ok hf (ub := ub) hzero _ hinit hub
    · intro i hi he
      exact (hcell i hi he).1.1.1.1.2
    · intro i hi he
      rcases eq_or_lt_of_le he with rfl | he
      · exact ha
      exact (hcell i hi he).1.1.1.2
    · intro j hj he _
      exact (hrow j hj he).1.1.1.1.1
  have hbok : MeanOK b := fun i hi he =>
    mean_sound hm hl haok hi he (ht i hi he) (hcell i hi he).2
  refine ⟨hbok, ?_⟩
  apply lower_ok hbok (lb := lb) hlb
  · intro j hj he
    exact (hrow j hj he).1.1.2
  · intro j hj he
    rcases eq_or_lt_of_le he with rfl | he
    · exact hf'
    exact (hrow j hj he).1.2

end TwoSieve.Grid.Rows
