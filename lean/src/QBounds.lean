import Delay
import LawInitial

namespace TwoSieve
open MeasureTheory Set Real

variable {μ : Measure ℝ}

theorem A_pos : 0 < A := by unfold A; positivity

theorem Law.q_zero (h : Law μ) {v : ℝ} (hv : v ≤ 0) : q μ v = 0 := by
  have hn : μ (Iio v) = 0 := measure_mono_null (fun _ hx => not_le.mpr (lt_of_lt_of_le hx hv))
    (ae_iff.mp h.support)
  simp [q, measureReal_def, hn]

theorem Law.q_initial (h : Law μ) {v : ℝ} (hv : 0 ≤ v) (h2 : v ≤ 2) : q μ v = v^2 :=
  h.initial h.cdf_deriv v hv h2

theorem q_nonneg (μ : Measure ℝ) (v : ℝ) : 0 ≤ q μ v := mul_nonneg A_pos.le measureReal_nonneg

theorem Law.q_mono (h : Law μ) : Monotone (q μ) := by
  let _ := h.prob
  exact fun _ _ hxy => mul_le_mul_of_nonneg_left (measureReal_mono (Iio_subset_Iio hxy)) A_pos.le

theorem Law.q_le_A (h : Law μ) (v : ℝ) : q μ v ≤ A := by
  let _ := h.prob
  exact mul_le_of_le_one_right A_pos.le measureReal_le_one

theorem Law.q_le_sq (h : Law μ) (v : ℝ) : q μ v ≤ v^2 := by
  rcases le_total v 0 with hv | hv
  · rw [h.q_zero hv]; exact sq_nonneg _
  rcases le_total v 2 with h2 | h2
  · exact (h.q_initial hv h2).le
  have hanti : AntitoneOn (fun x => q μ x / x^2) (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · exact fun _ hx => (h.delay hx).continuousAt.continuousWithinAt
    · exact fun _ hx => (h.delay (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 0 < x := interior_subset hx
      rw [(h.delay hx').deriv]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
        (q_nonneg _ _)) (by positivity)
  have hv' : 0 < v := by linarith
  have hh := hanti (show (2:ℝ) ∈ Ioi 0 by norm_num) hv' h2
  change q μ v / v^2 ≤ q μ 2 / 2^2 at hh
  rw [h.q_initial (by norm_num : (0:ℝ) ≤ 2) le_rfl, div_self (by norm_num)] at hh
  exact (div_le_one (by positivity)).mp hh

theorem Law.q_slope (h : Law μ) {v : ℝ} (hv : 0 < v) :
    0 ≤ deriv (q μ) v ∧ deriv (q μ) v ≤ 2*v := by
  rw [(h.q_deriv hv).deriv]
  refine ⟨div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (h.q_mono (by linarith)))) hv.le,
    (div_le_iff₀ hv).mpr ?_⟩
  nlinarith [h.q_le_sq v, q_nonneg μ (v-2)]

end TwoSieve
