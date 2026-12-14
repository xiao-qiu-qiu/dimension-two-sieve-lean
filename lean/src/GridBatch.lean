import GridShared
import GridQWindows

namespace TwoSieve.Grid
open MeasureTheory Packed

def checkRates (f T : ℕ → ℕ) :=
  (T 0 == 0) && scan (fun k => T (k+1) == reversed (rate f) (1000*k+999)) 0 10

def batchTest (T w : ℕ → ℕ) (i t : ℕ) : Bool :=
  let d := total w
  let h := dotRead (dotPack w) (highWindow i) + d*1000000
  let acc := 10^12 + up (2*h) (10^13)
  let p := up (acc^2) (qLo (mid i)) + 83334
  let v := dotRead (dotPack (leftCost w)) (window T (i-1)) +
    8*dotRead (dotPack (mainCost w)) (window T i) +
    dotRead (dotPack (rightCost w)) (window T (i+1))
  let j := dotRead (dotPack (mainCost w)) (lowWindow i) -
    total (fun j => w j ^ 2)*6000000000
  let a := fastA w
  let gross := ((a*a*pairWindow i) >>> 64000) % (2^160)
  let debit := d^2 * 10500000000
  decide (debit ≤ gross) && compareRow p v t d j ((gross-debit)/100)

def checkGroup (f b T : ℕ → ℕ) (start stop n cut : ℕ) :=
  initGroup f start stop n cut &&
    scan (fun i => batchTest T (weights n cut) i (b i)) start (stop-start)

def GroupValid (b : ℕ → ℕ) (start stop : ℕ) :=
  ∀ i, start ≤ i → i < stop → MeanAt i (b i)

variable {f b w T : ℕ → ℕ} {i t start stop n cut : ℕ} {μ : Measure ℝ}

lemma rateWindow (ht : checkRates f T = true) (hi : 999 ≤ i) (hi' : i < 10000) :
    window T i = reversed (rate f) i := by
  rw [checkRates, Bool.and_eq_true] at ht
  refine window_eq hi (fun j _ => (rate_small f j).trans_lt (by norm_num)) ?_
    (beq_iff_eq.mp ht.1)
  have hs := certify (start := 0) (stop := 10) ht.2
  exact fun k hk => beq_iff_eq.mp (hs k (Nat.zero_le _) (by omega))

lemma batchTest_eq (H : RowOK i f w) (ht : checkRates f T = true) :
    batchTest T w i t = baseTest qLo qHi f w i t := by
  have hi := H.lo
  have he := H.hi
  unfold baseTest squareSum account fastValid fastTotal fastGross fastDebit batchTest
  rw [H.expense_eq, H.linear_eq qHi_small, H.diagonal_eq qLo_small qLo_diag,
    lowWindow_eq hi he, highWindow_eq hi he, pairWindow_eq hi he,
    rateWindow ht (by omega : 999 ≤ i-1) (by omega),
    rateWindow ht (by omega : 999 ≤ i) (by omega),
    rateWindow ht (by omega : 999 ≤ i+1) (by omega)]
  rfl

structure QBounds (μ : Measure ℝ) : Prop where
  law : Law μ
  lo : ∀ j ≤ 58000, (qLo j:ℝ) ≤ q μ (j/2000)*10^12
  hi : ∀ j : ℕ, j ≤ 58000 → q μ (j/2000)*10^12 ≤ (qHi j:ℝ)

lemma group_valid (hq : QBounds μ) (hf : LowerOK f) (ha : Ascending f)
    (ht : checkRates f T = true) (hc : checkGroup f b T start stop n cut = true) :
    GroupValid b start stop := by
  rw [checkGroup, Bool.and_eq_true] at hc
  have hs := certify (start := start) (stop := stop) hc.2
  intro j hj hj'
  obtain ⟨H,hd⟩ := initGroup_sound ha hc.1 hj hj'
  have h : batchTest T (weights n cut) j (b j) = true := hs j hj hj'
  rw [batchTest_eq H ht] at h
  exact baseTest_sound hq.law (fun k hk => hq.lo k (by omega)) (fun k hk => hq.hi k (by omega))
    qLo_diag hf H hd h

end TwoSieve.Grid
