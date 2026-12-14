import GridFour
import GridAnalytic

namespace TwoSieve
open Grid MeasureTheory

theorem Law.q_four_bounds {μ : Measure ℝ} (h : Law μ) :
    13819290220831 / 10^12 ≤ q μ 4 ∧ q μ 4 ≤ 13819290222708 / 10^12 := by
  have he := initialTrace_valid.encloses_scaled h (by decide) 160000 le_rfl
  have ht : initialTrace 160000 = (863705638801944444, 863705638919211785) := four_endpoint
  rw [ht] at he
  norm_num [Encloses, scaled, halfScale] at he
  constructor <;> linarith [he.1,he.2]

theorem Law.q_four {μ : Measure ℝ} (h : Law μ) : 13 < q μ 4 := by
  linarith [h.q_four_bounds.1]

end TwoSieve
