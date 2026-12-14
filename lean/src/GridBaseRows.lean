import GridRows
import GridLookup

/-! Reading one 256-bit slot of a round certificate and propagating its bounds. -/

namespace TwoSieve.Grid.Rows
open MeasureTheory Packed

def readF (data : ℕ → ℕ) (i : ℕ) := data i % 1099511627776
def readB (data : ℕ → ℕ) (i : ℕ) := (data i >>> 40) % 1099511627776
def readA (data : ℕ → ℕ) (i : ℕ) := (data i >>> 80) % 17592186044416
def readUb (data : ℕ → ℕ) (i : ℕ) := (data i >>> 124) % 73786976294838206464
def readLb (data : ℕ → ℕ) (i : ℕ) := (data i >>> 190) % 73786976294838206464

def top (data : ℕ → ℕ) : Bool :=
  checkTop (fun i => (qTable i).1) (readUb data) (readA data) (readLb data) (readF data)

def initial (data : ℕ → ℕ) : ℕ → Bool :=
  checkRow (fun i => (qTable i).1) (fun _ => 0) (readUb data) (readA data) (readB data)
    (readLb data) (readF data) (fun _ _ => false)

def ordinary (previous data : ℕ → ℕ) (flag : ℕ → Bool) : ℕ → Bool :=
  checkRow (fun i => (qTable i).1) (readF previous) (readUb data) (readA data) (readB data)
    (readLb data) (readF data) (reuse (readB previous) flag)

variable {μ : Measure ℝ} {previous data : ℕ → ℕ} {flag : ℕ → Bool}

theorem start_ok (hm : Law μ)
    (hl : ∀ i, 3000 ≤ i → i ≤ 29000 → ((qTable (2*i)).1 : ℝ)/10^12 ≤ q μ (node i))
    (hTop : top data = true)
    (hRows : Certifies (initial data) 0 30000) :
    MeanOK (readB data) ∧ LowerOK (readF data) :=
  sound_both (l := fun i => (qTable i).1) (f := fun _ => 0) (ub := readUb data)
    (a := readA data) (b := readB data) (lb := readLb data) (f' := readF data)
    (trialOK := fun _ _ => false) hm hl (by simp) hTop hRows zero

theorem previous_mono (hRows : Certifies (ordinary previous data flag) 0 30000)
    (a b : ℕ) (ha : 4000 ≤ a) (hab : a ≤ b) (hb : b ≤ 30000) :
    readF previous a ≤ readF previous b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hak ih =>
    have h := hRows k (Nat.zero_le _) (by omega)
    simp only [ordinary, checkRow, ite_eq_right (not_lt.mpr (ha.trans hak)), Bool.and_eq_true,
      decide_eq_true_eq] at h
    exact (ih (by omega)).trans h.1.1.1.1.1

theorem next_ok (hm : Law μ)
    (hl : ∀ i, 3000 ≤ i → i ≤ 29000 → ((qTable (2*i)).1 : ℝ)/10^12 ≤ q μ (node i))
    (hf : MeanOK (readB previous) ∧ LowerOK (readF previous))
    (hTop : top data = true)
    (hRows : Certifies (ordinary previous data flag) 0 30000)
    (ht : (∀ a b, 4000 ≤ a → a ≤ b → b ≤ 30000 → readF previous a ≤ readF previous b) →
      ∀ i, flag i = true → MeanAt i (readB data i)) :
    MeanOK (readB data) ∧ LowerOK (readF data) :=
  sound_both (l := fun i => (qTable i).1) (f := readF previous) (ub := readUb data)
    (a := readA data) (b := readB data) (lb := readLb data) (f' := readF data)
    (trialOK := reuse (readB previous) flag) hm hl (reuse_sound (flag := flag) hf.1
    (fun i _ _ => ht (previous_mono hRows) i)) hTop hRows hf.2

end TwoSieve.Grid.Rows
