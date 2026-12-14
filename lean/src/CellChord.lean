import Transfer
import CellMean

/-! Interpolation of a one-cell Buchstab transfer in the squared coordinate. -/

namespace TwoSieve
open MeasureTheory

noncomputable def cellTail (F : ℝ → ℝ) (T b x : ℝ) : ℝ :=
  T - ∫ y in x..b, 2*y*F (y-1)

variable {a b x T l r : ℝ} {F : ℝ → ℝ}

private theorem cell_tail_integrable (hab : a ≤ b) (hF : AntitoneOn F (Set.Icc (a-1) (b-1))) :
    IntervalIntegrable (fun y => 2*y*F (y-1)) volume a b := by
  have hi : AntitoneOn (fun y => F (y-1)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro y hy z hz hyz
    exact hF ⟨sub_le_sub_right hy.1 _, sub_le_sub_right hy.2 _⟩
      ⟨sub_le_sub_right hz.1 _, sub_le_sub_right hz.2 _⟩ (sub_le_sub_right hyz _)
  exact hi.intervalIntegrable.continuousOn_mul (by fun_prop)

private theorem weighted_constant (a b c : ℝ) :
    (∫ y in a..b, 2*y*c) = (b^2-a^2)*c := by
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_id]
  ring

/-- In the coordinate `x²`, the transfer with decreasing integrand factor is concave. -/
theorem cell_chord (ha : 0 < a) (hab : a < b) (hF : AntitoneOn F (Set.Icc (a-1) (b-1)))
    (T : ℝ) (hx : x ∈ Set.Icc a b) :
    ((b^2-x^2)*cellTail F T b a + (x^2-a^2)*cellTail F T b b)/(b^2-a^2) ≤
      cellTail F T b x := by
  have hx0 := ha.trans_le hx.1
  have hL := cell_tail_integrable hx.1 (hF.mono (Set.Icc_subset_Icc le_rfl (sub_le_sub_right hx.2 1)))
  have hR := cell_tail_integrable hx.2 (hF.mono (Set.Icc_subset_Icc (sub_le_sub_right hx.1 1) le_rfl))
  have hc : Continuous (fun y : ℝ => 2*y*F (x-1)) := by fun_prop
  have hi (y : ℝ) (hy : y ∈ Set.Icc a b) : y-1 ∈ Set.Icc (a-1) (b-1) :=
    ⟨sub_le_sub_right hy.1 _, sub_le_sub_right hy.2 _⟩
  have hl := intervalIntegral.integral_mono_on hx.1 (hc.intervalIntegrable _ _) hL (by
    intro y hy
    have hy0 := ha.trans_le hy.1
    exact mul_le_mul_of_nonneg_left (hF (hi y ⟨hy.1, hy.2.trans hx.2⟩) (hi x hx)
      (sub_le_sub_right hy.2 _)) (by positivity))
  have hr := intervalIntegral.integral_mono_on hx.2 hR (hc.intervalIntegrable _ _) (by
    intro y hy
    have hy0 := hx0.trans_le hy.1
    exact mul_le_mul_of_nonneg_left (hF (hi x hx) (hi y ⟨hx.1.trans hy.1, hy.2⟩)
      (sub_le_sub_right hy.1 _)) (by positivity))
  rw [weighted_constant] at hl hr
  have hl' := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (pow_le_pow_left₀ hx0.le hx.2 2))
  have hr' := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr (pow_le_pow_left₀ ha.le hx.1 2))
  have hsq := sub_pos.mpr (pow_lt_pow_left₀ hab ha.le (by decide : (2 : ℕ) ≠ 0))
  unfold cellTail
  rw [intervalIntegral.integral_same, ← intervalIntegral.integral_add_adjacent_intervals hL hR,
    div_le_iff₀ hsq]
  linarith only [hl', hr']

/-- After division by `x²`, increasing endpoint data give a lower affine bound in `x`. -/
theorem cell_chord_lower (ha : 0 < a) (hab : a < b) (hF : AntitoneOn F (Set.Icc (a-1) (b-1)))
    (hlr : l ≤ r) (hl : a^2*l ≤ cellTail F T b a) (hr : b^2*r ≤ cellTail F T b b)
    (hx : x ∈ Set.Icc a b) :
    ((b-x)*l + (x-a)*r)/(b-a) ≤ cellTail F T b x / x^2 := by
  have hx0 := ha.trans_le hx.1
  have hb := ha.trans hab
  have hsq := sub_pos.mpr (pow_lt_pow_left₀ hab ha.le (by decide : (2 : ℕ) ≠ 0))
  have hch := (div_le_iff₀ hsq).mp (cell_chord ha hab hF T hx)
  have hl' := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (pow_le_pow_left₀ hx0.le hx.2 2))
  have hr' := mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr (pow_le_pow_left₀ ha.le hx.1 2))
  have hcorr := mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.1)
    (sub_nonneg.mpr hx.2)) (show 0 ≤ (a+b)*x + a*b by positivity)) (sub_nonneg.mpr hlr)
  rw [div_le_div_iff₀ (sub_pos.mpr hab) (sq_pos_of_pos hx0)]
  apply le_of_mul_le_mul_right _ (show 0 < a+b by positivity)
  linarith only [hch, hl', hr', hcorr]

/-- The upper bound follows by negating the integrand and the endpoint data. -/
theorem cell_chord_upper (ha : 0 < a) (hab : a < b) (hF : MonotoneOn F (Set.Icc (a-1) (b-1)))
    (hrl : r ≤ l) (hl : cellTail F T b a ≤ a^2*l) (hr : cellTail F T b b ≤ b^2*r)
    (hx : x ∈ Set.Icc a b) :
    cellTail F T b x / x^2 ≤ ((b-x)*l + (x-a)*r)/(b-a) := by
  have he (z : ℝ) : cellTail (fun t => -F t) (-T) b z = -cellTail F T b z := by
    simp only [cellTail, mul_neg, intervalIntegral.integral_neg]
    ring
  have h := cell_chord_lower (F := fun t => -F t) (T := -T) ha hab
    (fun _ hs _ ht hst => neg_le_neg (hF hs ht hst)) (neg_le_neg hrl)
    (by rw [he, mul_neg]; exact neg_le_neg hl) (by rw [he, mul_neg]; exact neg_le_neg hr) hx
  rw [he, mul_neg, mul_neg, ← neg_add, neg_div, neg_div, neg_le_neg_iff] at h
  exact h

end TwoSieve
