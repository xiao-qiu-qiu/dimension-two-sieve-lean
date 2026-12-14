import GridBaseRows
import GridBatch

namespace TwoSieve.Grid
open MeasureTheory Packed Rows

def mark (a b i : ℕ) := decide (a ≤ i ∧ i < b)
def unionMark (l r : ℕ → Bool) (i : ℕ) := l i || r i

def Verified (data : ℕ → ℕ) := MeanOK (readB data) ∧ LowerOK (readF data)

def MarkedOK (b : ℕ → ℕ) (flag : ℕ → Bool) := ∀ i, flag i = true → MeanAt i (b i)

variable {b previous data T : ℕ → ℕ} {l r flag : ℕ → Bool} {μ : Measure ℝ}

theorem MarkedOK.join (hl : MarkedOK b l) (hr : MarkedOK b r) :
    MarkedOK b (unionMark l r) := by
  intro i hi
  rw [unionMark, Bool.or_eq_true] at hi
  exact hi.elim (hl i) (hr i)

theorem mark_ok (hq : QBounds μ) (hf : LowerOK (readF previous))
    (ha : Ascending (readF previous)) (ht : checkRates (readF previous) T = true)
    {start stop n cut : ℕ}
    (hc : checkGroup (readF previous) b T start stop n cut = true) :
    MarkedOK b (mark start stop) := by
  intro i hi
  rw [mark, decide_eq_true_eq] at hi
  exact group_valid hq hf ha ht hc i hi.1 hi.2

theorem QBounds.even (hq : QBounds μ) (i : ℕ) (_hi : 3000 ≤ i) (he : i ≤ 29000) :
    ((qTable (2*i)).1:ℝ)/10^12 ≤ q μ (node i) := by
  have h := hq.lo (2*i) (by omega)
  rw [show ((2*i:ℕ):ℝ)/2000 = node i by unfold node; push_cast; ring] at h
  exact (div_le_iff₀ (by norm_num)).mpr h

theorem start_verified (hq : QBounds μ) (ht : top data = true)
    (hr : Certifies (initial data) 0 30000) : Verified data :=
  start_ok hq.law hq.even ht hr

theorem step_verified (hq : QBounds μ) (hp : Verified previous) (ht : top data = true)
    (hr : Certifies (ordinary previous data flag) 0 30000)
    (hf : Ascending (readF previous) → MarkedOK (readB data) flag) : Verified data :=
  next_ok hq.law hq.even hp ht hr hf

theorem endpoint (h : Verified data) {n : ℕ} (he : readF data 4210 = n)
    (hn : 20000000 ≤ n) : 1/50000 ≤ lower (421/100) := by
  have hp : 0 < readF data 4210 := by omega
  have ha := (h.2 4210 (by decide) (by decide) hp).trans
    (lowerTail_le (by norm_num [node]) (by norm_num [node]))
  rw [show node 4210 = 421/100 by norm_num [node], he] at ha
  have hn' : (20000000:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [ha,hn']

end TwoSieve.Grid
