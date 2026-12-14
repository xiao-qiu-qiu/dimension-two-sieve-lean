import QBounds
import GammaBound
import Mathlib.Analysis.Convex.Deriv

/-! Derivative and interpolation bounds for the normalized concentration law. -/

namespace TwoSieve
open MeasureTheory Set Real Filter
open scoped Topology

variable {μ : Measure ℝ}

theorem A_lt_26 : A < 26 := by
  have h := DimensionTwoSieve.normalization_bounds.1
  rw [neg_mul, Real.exp_neg, ← one_div] at h
  unfold A
  have he := Real.exp_pos (2 * Real.eulerMascheroniConstant)
  field_simp at h
  linarith

theorem Law.q_deriv_nonpos_axis (h : Law μ) {v : ℝ} (hv : v ≤ 0) :
    HasDerivAt (q μ) 0 v := by
  rcases hv.eq_or_lt with rfl | hv
  · rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
    have ht : Tendsto (fun x : ℝ => |x|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto id (𝓝[≠] (0 : ℝ)) (𝓝 0)).abs
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := hx
    rw [sub_zero, slope_def_field, h.q_zero le_rfl, sub_zero, sub_zero, Real.norm_eq_abs,
      abs_div, abs_of_nonneg (q_nonneg _ _), div_le_iff₀ (abs_pos.mpr hx'), ← sq, sq_abs]
    exact h.q_le_sq _
  · apply (hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hv] with x hx
    exact h.q_zero (le_of_lt hx)

theorem Law.q_hasDerivAt (h : Law μ) (v : ℝ) : HasDerivAt (q μ) (deriv (q μ) v) v := by
  rcases le_or_gt v 0 with hv | hv
  · exact (h.q_deriv_nonpos_axis hv).differentiableAt.hasDerivAt
  · exact (h.q_deriv hv).differentiableAt.hasDerivAt

theorem Law.q_deriv_bound (h : Law μ) (v : ℝ) : |deriv (q μ) v| ≤ 11 := by
  rcases le_or_gt v 0 with hv | hv
  · rw [(h.q_deriv_nonpos_axis hv).deriv]; norm_num
  rw [abs_of_nonneg (h.q_slope hv).1]
  rcases le_or_gt v 5 with hv5 | hv5
  · linarith [(h.q_slope hv).2]
  rw [(h.q_deriv hv).deriv, div_le_iff₀ hv]
  linarith [h.q_le_A v, A_lt_26, q_nonneg μ (v-2)]

/-- The delay term is differentiable even at the join, since `q'(0) = 0`. -/
theorem Law.q_second_deriv (h : Law μ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (deriv (q μ)) ((deriv (q μ) v - 2*deriv (q μ) (v-2)) / v) v := by
  have hd : HasDerivAt (fun x => q μ (x-2)) (deriv (q μ) (v-2)) v := by
    simpa only [mul_one, Function.comp_def] using
      (h.q_hasDerivAt (v-2)).comp v ((hasDerivAt_id' v).sub_const 2)
  have hh := (((h.q_hasDerivAt v).sub hd).const_mul 2).div (hasDerivAt_id' v) hv.ne'
  refine (hh.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [(h.q_deriv hv).deriv]
    simp only [Pi.sub_apply]
    field_simp
    ring
  · filter_upwards [lt_mem_nhds hv] with x hx
    exact (h.q_deriv hx).deriv

theorem Law.q_second_deriv_bound (h : Law μ) {v : ℝ} (hv : 0 < v) :
    |deriv (deriv (q μ)) v| ≤ 4 := by
  have hs := h.q_slope hv
  have hd : 0 ≤ deriv (q μ) (v-2) ∧ deriv (q μ) (v-2) ≤ 2*v := by
    rcases le_or_gt (v-2) 0 with ht | ht
    · rw [(h.q_deriv_nonpos_axis ht).deriv]; exact ⟨le_rfl, by linarith⟩
    exact ⟨(h.q_slope ht).1, by linarith [(h.q_slope ht).2]⟩
  rw [(h.q_second_deriv hv).deriv, abs_le, le_div_iff₀ hv, div_le_iff₀ hv]
  constructor <;> linarith

theorem q_convex_shift (h : Law μ) (s : ℝ) (hs : |s| ≤ 1) :
    ConvexOn ℝ (Ici (0 : ℝ)) (fun x => 2*x^2 + s*q μ x) := by
  have hd (x : ℝ) : HasDerivAt (fun y => 2*y^2) (4*x) x := by
    convert ((hasDerivAt_id' x).pow 2).const_mul 2 using 1
    ring
  have hpos {x : ℝ} (hx : x ∈ interior (Ici (0 : ℝ))) : 0 < x := by
    rwa [interior_Ici, mem_Ioi] at hx
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := fun x => 4*x + s*deriv (q μ) x)
    (f'' := fun x => 4 + s*deriv (deriv (q μ)) x) (convex_Ici _)
    ((continuous_const.mul (continuous_id.pow 2)).add
      (continuous_const.mul h.q_continuous)).continuousOn ?_ ?_ ?_
  · exact fun x _ => ((hd x).add ((h.q_hasDerivAt x).const_mul s)).hasDerivWithinAt
  · intro x hx
    have hdd := (h.q_second_deriv (hpos hx)).differentiableAt.hasDerivAt
    exact ((hasDerivAt_const_mul 4).add (hdd.const_mul s)).hasDerivWithinAt
  · intro x hx
    have hb : |s * deriv (deriv (q μ)) x| ≤ 1 * 4 := by
      rw [abs_mul]
      exact mul_le_mul hs (h.q_second_deriv_bound (hpos hx)) (abs_nonneg _) zero_le_one
    linarith only [(abs_le.mp hb).1]

private theorem q_interpolation_side (h : Law μ) {x a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hx : x ∈ Set.Icc a b) (s : ℝ) (hs : |s| ≤ 1) :
    s * (q μ x - ((b-x)*q μ a + (x-a)*q μ b)/(b-a)) ≤ 2 * (b-x) * (x-a) := by
  have hp := sub_pos.mpr hab
  have h₁ := div_nonneg (sub_nonneg.mpr hx.2) hp.le
  have h₂ := div_nonneg (sub_nonneg.mpr hx.1) hp.le
  have hsum : (b-x)/(b-a) + (x-a)/(b-a) = 1 := by field_simp; ring
  have heq : (b-x)/(b-a)*a + (x-a)/(b-a)*b = x := by field_simp; ring
  have hcv := (q_convex_shift h s hs).2 (show a ∈ Ici (0 : ℝ) from ha)
    (show b ∈ Ici (0 : ℝ) from ha.trans hab.le) h₁ h₂ hsum
  simp only [smul_eq_mul, heq] at hcv
  field_simp at hcv ⊢
  linarith only [hcv]

/-- The interpolation error bound holds on intervals crossing the join at `2`. -/
theorem Law.q_interpolation (h : Law μ) {x a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hx : x ∈ Set.Icc a b) :
    |q μ x - ((b-x)*q μ a + (x-a)*q μ b)/(b-a)| ≤ (b-a)^2/2 := by
  refine le_trans (b := 2 * (b-x) * (x-a)) ?_ ?_
  · rw [abs_le]
    constructor
    · linarith only [q_interpolation_side h ha hab hx (-1) (by norm_num)]
    · simpa using q_interpolation_side h ha hab hx 1 (by norm_num)
  · linarith only [sq_nonneg (a + b - 2*x)]

end TwoSieve
