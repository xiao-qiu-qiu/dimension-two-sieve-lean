import QInterpolation
import Envelope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Cellwise trapezoidal upper bounds with the Buchstab weight. -/

namespace TwoSieve
open MeasureTheory

variable {a b l r : ℝ}

theorem weighted_affine_integral (hab : a < b) (l r : ℝ) :
    (∫ x in a..b, 2*(x+1)*(((b-x)*l + (x-a)*r)/(b-a))) =
      ((b+1)^2 - (a+1)^2)*((l+r)/2) - (b-a)^2*(l-r)/6 := by
  let c := 2 * (b*l - a*r) / (b-a)
  let d := 2 * ((b-1)*l - (a-1)*r) / (b-a)
  let e := 2 * (r-l) / (b-a)
  have hpoly (x : ℝ) : 2*(x+1)*(((b-x)*l + (x-a)*r)/(b-a)) = c + d*x + e*x^2 := by
    dsimp [c, d, e]
    ring
  have hd : IntervalIntegrable (fun x => d*x) volume a b :=
    (by fun_prop : Continuous (fun x => d*x)).intervalIntegrable _ _
  have he : IntervalIntegrable (fun x => e*x^2) volume a b :=
    (by fun_prop : Continuous (fun x => e*x^2)).intervalIntegrable _ _
  simp_rw [hpoly]
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add hd) he,
    intervalIntegral.integral_add intervalIntegrable_const hd, intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow]
  dsimp [c, d, e]
  have h := sub_pos.mpr hab
  field_simp
  ring

/-- An increasing linear weight gives the smaller, right-hand endpoint more weight. -/
theorem cell_mean {F : ℝ → ℝ} (ha : 0 < a) (hab : a < b)
    (hF : AntitoneOn F (Set.Icc a b))
    (hbound : ∀ x ∈ Set.Icc a b, F x ≤ ((b-x)*l + (x-a)*r)/(b-a)) (hrl : r ≤ l) :
    (∫ x in a..b, 2*(x+1)*F x) ≤ ((b+1)^2 - (a+1)^2)*((l+r)/2) := by
  have hi : IntervalIntegrable (fun x => 2*(x+1)*F x) volume a b := by
    rw [← Set.uIcc_of_le hab.le] at hF
    exact hF.intervalIntegrable.continuousOn_mul (by fun_prop)
  have hc : Continuous (fun x : ℝ => 2*(x+1)*(((b-x)*l + (x-a)*r)/(b-a))) := by
    fun_prop
  refine (intervalIntegral.integral_mono_on hab.le hi (hc.intervalIntegrable _ _)
    (fun x hx => mul_le_mul_of_nonneg_left (hbound x hx) (by have := ha.trans_le hx.1; positivity))).trans ?_
  rw [weighted_affine_integral hab]
  exact sub_le_self _ (div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hrl)) (by norm_num))

private theorem reciprocal_affine {u v x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b)
    (hu : 0 < u) (hv : 0 < v) :
    1 / (((b-x)*u + (x-a)*v)/(b-a)) ≤ ((b-x)*(1/u) + (x-a)*(1/v))/(b-a) := by
  have hd := sub_pos.mpr hab
  have h1 := sub_nonneg.mpr hx.1
  have h2 := sub_nonneg.mpr hx.2
  have hpos : 0 < (b-x)*u + (x-a)*v := by
    rcases hx.1.eq_or_lt with h | h
    · subst x
      simpa using mul_pos hd hu
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h2 hu.le) (mul_pos (sub_pos.mpr h) hv)
  field_simp
  linarith only [mul_nonneg (mul_nonneg h2 h1) (sq_nonneg (u-v))]

/-- Subtract the interpolation error from both `q` values before taking reciprocals. -/
theorem Law.upper_cell_mean {μ : Measure ℝ} (h : Law μ) (ha : 0 < a) (hab : a < b)
    (hpos : (b-a)^2/2 < q μ a) :
    (∫ x in a..b, 2*(x+1)*upper x) ≤ ((b+1)^2 - (a+1)^2) *
      ((1/(q μ a - (b-a)^2/2) + 1/(q μ b - (b-a)^2/2))/2) := by
  let E := (b-a)^2/2
  have hq := h.q_mono hab.le
  have hu : 0 < q μ a - E := sub_pos.mpr hpos
  have hv : 0 < q μ b - E := sub_pos.mpr (hpos.trans_le hq)
  apply cell_mean ha hab (upper_anti.mono fun x hx => ha.trans_le hx.1) _
    (one_div_le_one_div_of_le hu (sub_le_sub_right hq E))
  intro x hx
  have hd := sub_pos.mpr hab
  have hc : ((b-x)*(q μ a-E) + (x-a)*(q μ b-E))/(b-a) ≤ q μ x := by
    rw [show ((b-x)*(q μ a-E) + (x-a)*(q μ b-E))/(b-a) =
      ((b-x)*q μ a + (x-a)*q μ b)/(b-a) - E by field_simp; ring]
    unfold E
    linarith only [(abs_le.mp (h.q_interpolation ha.le hab hx)).1]
  have hlo : 0 < ((b-x)*(q μ a-E) + (x-a)*(q μ b-E))/(b-a) := by
    refine lt_of_lt_of_le hu ?_
    rw [le_div_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hx.1)]
  exact (h.upper_le (ha.trans_le hx.1)).trans
    ((one_div_le_one_div_of_le hlo hc).trans (reciprocal_affine hab hx hu hv))

end TwoSieve
