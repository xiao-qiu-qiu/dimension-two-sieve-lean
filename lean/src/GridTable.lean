import GridAnalytic
import GridFullProof
import GridCoarseCheck

namespace TwoSieve.Grid
open MeasureTheory

private theorem roundOut_encloses {t : Bounds} {x : ℝ} (ht : Encloses t x) (k : Nat) :
    Encloses (roundOut k t) (x * (k:ℝ)^2 / scaledDen) := by
  have hd : 0 < scaledDen := by decide
  have hd' : 0 < (scaledDen : ℝ) := by exact_mod_cast hd
  refine ⟨(le_div_iff₀ hd').mpr ?_, (div_le_iff₀ hd').mpr ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right ht.1 (sq_nonneg _))
    change ((t.1 * (k*k) / scaledDen : ℕ) : ℝ) * scaledDen ≤ _
    rw [sq]
    exact_mod_cast Nat.div_mul_le_self (t.1 * (k*k)) scaledDen
  · refine (mul_le_mul_of_nonneg_right ht.2 (sq_nonneg _)).trans ?_
    change _ ≤ (up (t.2 * (k*k)) scaledDen : ℝ) * scaledDen
    rw [sq]
    exact_mod_cast up_spec (t.2 * (k*k)) scaledDen hd

/-- Every integer pair in the coarse table encloses the scaled value of the
concentration law, including its zero and final samples. -/
theorem qTable_spec {μ : Measure ℝ} (h : Law μ) {j : ℕ} (hj : j ≤ 58000) :
    Encloses (qTable j) (10^12 * q μ ((j:ℝ)/2000)) := by
  have he := GridFull.checked.encloses_scaled h (by decide) (20*j) (by omega)
  have hr := roundOut_encloses he (20*j)
  rw [scaled_mul_sq h (by decide)] at hr
  rw [qTable_matches hj]
  change Encloses (roundOut (20*j) (GridFull.raw (20*j))) _
  convert hr using 1
  norm_num [scaledDen, Packed.half]
  rw [show 20 * (j : ℝ) / 40000 = (j:ℝ)/2000 by ring]
  ring

end TwoSieve.Grid
