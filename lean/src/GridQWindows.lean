import GridQDefs
import GridProducts
import Mathlib.Tactic.IntervalCases

namespace TwoSieve.Grid
open Packed

private theorem entry_bound (n : ℕ) : n % 18446744073709551616 ≤ 10^24 :=
  (Nat.mod_lt _ (by decide : 0 < 18446744073709551616)).le.trans (by decide)

theorem qLo_small : SmallEntries qLo := fun _ => entry_bound _

theorem qHi_small : SmallEntries qHi := fun _ => entry_bound _

set_option maxHeartbeats 100000000
set_option maxRecDepth 50000

private def enough (j : ℕ) := decide (6000000000 ≤ qLo j)

private theorem diag₁ : Certifies enough 4000 9000 := certify (by decide +kernel)
private theorem diag₂ : Certifies enough 9000 14000 := certify (by decide +kernel)
private theorem diag₃ : Certifies enough 14000 18001 := certify (by decide +kernel)

theorem qLo_diag : DiagonalOK qLo := by
  intro k hk he
  exact of_decide_eq_true (((diag₁.join diag₂).join diag₃) k hk (Nat.lt_succ_of_le he))

private theorem low_block {r k : ℕ} (hr : r = 1 ∨ r = 3) (hk : k < 5) :
    QData.low r (k+1) = reversed (qStride qLo r) (1000*k+999) := by
  rcases hr with rfl | rfl <;> interval_cases k <;> decide +kernel

private theorem high_block {r k : ℕ} (hr : r = 1 ∨ r = 3) (hk : k < 5) :
    QData.high r (k+1) = reversed (qStride qHi r) (1000*k+999) := by
  rcases hr with rfl | rfl <;> interval_cases k <;> decide +kernel

private theorem pair_block {r k : ℕ} (hr : r < 10) (hk : k < 3) :
    QData.pair r (k+1) = fastQ qLo (10*(401*k+400)+r) := by
  interval_cases r <;> interval_cases k <;> decide +kernel

theorem lowWindow_eq {i : ℕ} (hi : 4000 ≤ i) (he : i < 9000) :
    lowWindow i = reversed (qStride qLo ((2*i-1)%4)) ((2*i-1)/4) := by
  have hr : (2*i-1)%4 = 1 ∨ (2*i-1)%4 = 3 := by omega
  apply window_eq (by omega)
  · exact fun _ _ => lt_of_le_of_lt (qLo_small _) (by decide)
  · exact fun k hk => low_block hr (by omega)
  · rcases hr with h | h <;> rw [h] <;> decide +kernel

theorem highWindow_eq {i : ℕ} (hi : 4000 ≤ i) (he : i < 9000) :
    highWindow i = reversed (qStride qHi ((2*i-1)%4)) ((2*i-1)/4) := by
  have hr : (2*i-1)%4 = 1 ∨ (2*i-1)%4 = 3 := by omega
  apply window_eq (by omega)
  · exact fun _ _ => lt_of_le_of_lt (qHi_small _) (by decide)
  · exact fun k hk => high_block hr (by omega)
  · rcases hr with h | h <;> rw [h] <;> decide +kernel

theorem pairWindow_eq {i : ℕ} (hi : 4000 ≤ i) (he : i < 9000) :
    pairWindow i = fastQ qLo i := by
  apply qWindow_eq hi
  · exact fun _ _ => lt_of_le_of_lt (qLo_small _) (by decide)
  · exact fun k hk => pair_block (by omega) (by omega)
  · have hz (r : ℕ) (hr : r < 10) : QData.pair r 0 = 0 := by
      interval_cases r <;> decide +kernel
    exact hz _ (by omega)

end TwoSieve.Grid
