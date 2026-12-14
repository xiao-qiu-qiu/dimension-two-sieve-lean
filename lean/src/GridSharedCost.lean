import GridCost

/-! Direct reciprocal cost for an arbitrary weight vector shared by several cells. -/

namespace TwoSieve.Grid
open Finset

def expense (f w : ℕ → ℕ) (i : ℕ) :=
  total fun j => w j ^ 2 * priceDen f i j

variable {f w : ℕ → ℕ} {i : ℕ}

theorem RowOK.expense_bound (H : RowOK i f w) (hf : LowerOK f) :
    (H.price hf).costBound ≤ (expense f w i:ℝ)/(24*10^38) := by
  rw [Trial.Prices.costBound, expense, total_active w _ (by intro j h; simp [h]), sum_div]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨_,hl,hm,hr⟩ := H.prices j hj
  have hk : 0 < mid j := by unfold mid; omega
  have hm' : (2*node j+1/1000)/(1/1000) = (mid j:ℝ) := by
    unfold node mid
    push_cast
    ring
  have hh : (H.price hf).harmonic j ≤ (priceDen f i j:ℝ)/(12*mid j*10^12) := by
    unfold Trial.Prices.harmonic
    change harmonicR ((2*node j+1/1000)/(1/1000)) _ _ _ ≤ _
    rw [hm']
    exact harmonic_upper hl (hl.trans_le hm) (hl.trans_le (hm.trans hr)) hk
  change 1/1000*(node j+1/1000/2)*((w j:ℝ)/10^10)^2 * (H.price hf).harmonic j ≤ _
  refine (mul_le_mul_of_nonneg_left hh (by unfold node; positivity)).trans_eq ?_
  rw [show node j+1/1000/2 = (mid j:ℝ)/2000 by unfold node mid; push_cast; ring,
    Nat.cast_mul, Nat.cast_pow]
  have hk' : (0:ℝ) < mid j := by exact_mod_cast hk
  field_simp
  ring

end TwoSieve.Grid
