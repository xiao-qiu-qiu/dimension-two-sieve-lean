import GridAmounts

namespace TwoSieve.Grid
open Finset

def denominator (k l m r : ℕ) : ℕ :=
  (2*k+1)*up (10^24) l + 8*k*up (10^24) m + (2*k-1)*up (10^24) r

def priceDen (f : ℕ → ℕ) (i j : ℕ) :=
  denominator (mid j) (f (i-j-1)) (f (i-j)) (f (i-j+1))

/-- The weight is rounded down. Any choice of the integer proposal `e` is allowed. -/
def trialWeight (f e : ℕ → ℕ) (i j : ℕ) : ℕ :=
  if j = 0 ∨ f (i-j-1) = 0 then 0
  else e j * (12*mid j) * 10^17 / priceDen f i j

lemma harmonic_upper {l m r k : ℕ} (hl : 0 < l) (hm : 0 < m)
    (hr : 0 < r) (hk : 0 < k) :
    harmonicR k ((l:ℝ)/10^12) ((m:ℝ)/10^12) ((r:ℝ)/10^12) ≤
      (denominator k l m r:ℝ)/(12*k*10^12) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have ha := mul_le_mul_of_nonneg_left (reciprocal_up hl le_rfl)
    (by positivity : 0 ≤ 2*(k:ℝ)+1)
  have hb := mul_le_mul_of_nonneg_left (reciprocal_up hm le_rfl)
    (by positivity : 0 ≤ 8*(k:ℝ))
  have hc := mul_le_mul_of_nonneg_left (reciprocal_up hr le_rfl)
    (by linarith : 0 ≤ 2*(k:ℝ)-1)
  unfold harmonicR denominator
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega)]
  push_cast
  rw [mul_comm (12*(k:ℝ)), ← div_div _ ((10:ℝ)^12) (12*(k:ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans (le_of_eq ?_) ((add_le_add (add_le_add ha hb) hc).trans_eq (by ring))
  ring

private lemma weight_bound {l m r k e w : ℕ} (hl : 0 < l) (hm : 0 < m)
    (hr : 0 < r) (hk : 0 < k)
    (hw : w * denominator k l m r ≤ e * (12*k) * 10^17) :
    (w:ℝ)/10^10 * harmonicR k ((l:ℝ)/10^12) ((m:ℝ)/10^12) ((r:ℝ)/10^12) ≤
      (e:ℝ)/10^5 := by
  refine (mul_le_mul_of_nonneg_left (harmonic_upper hl hm hr hk) (by positivity)).trans ?_
  have h : (w:ℝ)*denominator k l m r ≤ (e:ℝ)*(12*k)*10^17 := by exact_mod_cast hw
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [h]

variable {f w e : ℕ → ℕ} {i : ℕ}

lemma trialWeight_bound (f e : ℕ → ℕ) (i j : ℕ) :
    trialWeight f e i j * priceDen f i j ≤ e j * (12*mid j) * 10^17 := by
  unfold trialWeight
  split
  · rw [zero_mul]
    exact Nat.zero_le _
  · exact Nat.div_mul_le_self _ _

theorem RowOK.cost_bound (H : RowOK i f w) (hf : LowerOK f)
    (hw : ∀ j, w j * priceDen f i j ≤ e j * (12*mid j) * 10^17) :
    (H.price hf).costBound ≤ (costSum w e:ℝ)/(2*10^21) := by
  rw [Trial.Prices.costBound, costSum, total_active w _ (by intro j h; simp [h]), sum_div]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨_,hl,hm,hr⟩ := H.prices j hj
  have hk : 0 < mid j := by unfold mid; omega
  have hh := weight_bound hl (hl.trans_le hm) (hl.trans_le (hm.trans hr)) hk (hw j)
  have hm' : (2*node j+1/1000)/(1/1000) = (mid j:ℝ) := by
    unfold node mid
    push_cast
    ring
  have hh' : (w j:ℝ)/10^10 * (H.price hf).harmonic j ≤ (e j:ℝ)/10^5 := by
    unfold Trial.Prices.harmonic
    change _ * harmonicR ((2*node j+1/1000)/(1/1000)) _ _ _ ≤ _
    rw [hm']
    exact hh
  have hs := mul_le_mul_of_nonneg_left hh'
    (show (0:ℝ) ≤ 1/1000*(node j+1/1000/2)*((w j:ℝ)/10^10) by unfold node; positivity)
  change 1/1000*(node j+1/1000/2)*((w j:ℝ)/10^10)^2 * (H.price hf).harmonic j ≤ _
  refine le_trans (le_of_eq (by ring)) (hs.trans_eq ?_)
  unfold node mid
  push_cast
  ring

end TwoSieve.Grid
