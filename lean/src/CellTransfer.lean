import CellChord
import BaseThirty

/-! Exact lower and upper transfers between adjacent grid cells. -/

namespace TwoSieve
open MeasureTheory
noncomputable section

def LowerTail (a : ℝ) := cellTail upper (900*(1/A) - 1/10^8) 30 a
def UpperTail (a : ℝ) := cellTail lower (29^2 * upper 29) 29 a

variable {a b x l r : ℝ}

theorem lowerTail_le (ha : 1 < a) (hb : a ≤ 30) :
    LowerTail a ≤ a^2 * lower a := by
  unfold LowerTail cellTail
  linarith only [buchstab_lower ha hb, base_thirty]

theorem le_upperTail (ha : 1 ≤ a) (hb : a ≤ 29) :
    a^2 * upper a ≤ UpperTail a := buchstab_upper (zero_lt_one.trans_le ha) hb

private theorem upper_integrable_shift (ha : 1 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x => 2*x*upper (x-1)) volume a b := by
  have h : AntitoneOn (fun x => upper (x-1)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro x hx y hy hxy
    exact upper_anti (sub_pos.mpr (ha.trans_le hx.1)) (sub_pos.mpr (ha.trans_le hy.1))
      (sub_le_sub_right hxy _)
  exact h.intervalIntegrable.continuousOn_mul (by fun_prop)

private theorem lower_integrable_shift (a b : ℝ) :
    IntervalIntegrable (fun x => 2*x*lower (x-1)) volume a b := by
  have h : Monotone (fun x => lower (x-1)) := fun _ _ h => lower_mono (sub_le_sub_right h _)
  exact h.intervalIntegrable.continuousOn_mul (by fun_prop)

theorem lowerTail_split (ha : 1 < a) (hab : a ≤ b) (hb : b ≤ 30) :
    LowerTail a = cellTail upper (LowerTail b) b a := by
  unfold LowerTail cellTail
  rw [← intervalIntegral.integral_add_adjacent_intervals (upper_integrable_shift ha hab)
    (upper_integrable_shift (ha.trans_le hab) hb)]
  ring

theorem upperTail_split (a b : ℝ) :
    UpperTail a = cellTail lower (UpperTail b) b a := by
  unfold UpperTail cellTail
  rw [← intervalIntegral.integral_add_adjacent_intervals (lower_integrable_shift a b)
    (lower_integrable_shift b 29)]
  ring

theorem lower_cell_point (ha : 1 < a) (hab : a < b) (hb : b ≤ 30)
    (hlr : l ≤ r) (hl : a^2*l ≤ LowerTail a) (hr : b^2*r ≤ LowerTail b)
    (hx : x ∈ Set.Icc a b) : ((b-x)*l + (x-a)*r)/(b-a) ≤ lower x := by
  have hx' := ha.trans_le hx.1
  have hf : AntitoneOn upper (Set.Icc (a-1) (b-1)) :=
    upper_anti.mono fun _ ht => (sub_pos.mpr ha).trans_le ht.1
  have hcell := cell_chord_lower (zero_lt_one.trans ha) hab hf hlr
    (hl.trans_eq (lowerTail_split ha hab.le hb))
    (hr.trans_eq (lowerTail_split (ha.trans hab) le_rfl hb)) hx
  rw [← lowerTail_split hx' hx.2 hb] at hcell
  refine hcell.trans ((div_le_iff₀ (sq_pos_of_pos (zero_lt_one.trans hx'))).mpr ?_)
  rw [mul_comm]
  exact lowerTail_le hx' (hx.2.trans hb)

theorem upper_cell_point (ha : 1 < a) (hab : a < b) (hb : b ≤ 29)
    (hrl : r ≤ l) (hl : UpperTail a ≤ a^2*l) (hr : UpperTail b ≤ b^2*r)
    (hx : x ∈ Set.Icc a b) : upper x ≤ ((b-x)*l + (x-a)*r)/(b-a) := by
  have hx' := ha.trans_le hx.1
  have hcell := cell_chord_upper (zero_lt_one.trans ha) hab (lower_mono.monotoneOn _) hrl
    ((upperTail_split a b).symm.le.trans hl) ((upperTail_split b b).symm.le.trans hr) hx
  rw [← upperTail_split] at hcell
  refine le_trans ((le_div_iff₀ (sq_pos_of_pos (zero_lt_one.trans hx'))).mpr ?_) hcell
  rw [mul_comm]
  exact le_upperTail hx'.le (hx.2.trans hb)

/-- The lower bound integrates the affine interpolant exactly after shifting the cell. -/
theorem lower_cell_integral (ha : 1 < a) (hab : a < b) (hb : b ≤ 30)
    (hlr : l ≤ r) (hl : a^2*l ≤ LowerTail a) (hr : b^2*r ≤ LowerTail b) :
    ((b+1)^2 - (a+1)^2)*((l+r)/2) + (b-a)^2*(r-l)/6 ≤
      ∫ y in (a+1)..(b+1), 2*y*lower (y-1) := by
  have hc : Continuous (fun x : ℝ => 2*(x+1)*(((b-x)*l + (x-a)*r)/(b-a))) := by
    fun_prop
  have hi : IntervalIntegrable (fun x => 2*(x+1)*lower x) volume a b :=
    lower_mono.intervalIntegrable.continuousOn_mul (by fun_prop)
  have h := intervalIntegral.integral_mono_on hab.le (hc.intervalIntegrable _ _) hi
    (fun x hx => mul_le_mul_of_nonneg_left (lower_cell_point ha hab hb hlr hl hr hx)
      (by linarith [hx.1]))
  rw [weighted_affine_integral hab] at h
  rw [← intervalIntegral.integral_comp_add_right (fun y => 2*y*lower (y-1)) 1]
  simp only [add_sub_cancel_right]
  linarith only [h]

/-- Even when the right endpoint estimate increases, antitonicity bounds the whole
cell by the left endpoint. -/
theorem upper_cell_integral (ha : 1 < a) (hab : a < b) (hb : b ≤ 29)
    (hl : UpperTail a ≤ a^2*l) (hr : UpperTail b ≤ b^2*r) :
    (∫ x in a..b, 2*(x+1)*upper x) ≤ ((b+1)^2 - (a+1)^2)*((l+r)/2) := by
  have ha0 := zero_lt_one.trans ha
  have hf : AntitoneOn upper (Set.Icc a b) := upper_anti.mono fun _ hx => ha0.trans_le hx.1
  rcases le_total r l with hrl | hlr
  · exact cell_mean ha0 hab hf (fun _ hx => upper_cell_point ha hab hb hrl hl hr hx) hrl
  have hleft : upper a ≤ l := le_of_mul_le_mul_left
    ((le_upperTail ha.le (hab.le.trans hb)).trans hl) (sq_pos_of_pos ha0)
  have hbound (x : ℝ) (hx : x ∈ Set.Icc a b) :
      upper x ≤ ((b-x)*l + (x-a)*l)/(b-a) := by
    rw [show ((b-x)*l + (x-a)*l)/(b-a) = l by have := sub_pos.mpr hab; field_simp; ring]
    exact (hf ⟨le_rfl, hab.le⟩ hx hx.1).trans hleft
  have hpos := sub_nonneg.mpr (pow_le_pow_left₀ (show 0 ≤ a+1 by linarith)
    (show a+1 ≤ b+1 by linarith) 2)
  exact (cell_mean ha0 hab hf hbound le_rfl).trans
    (mul_le_mul_of_nonneg_left (by linarith only [hlr]) hpos)

end
end TwoSieve
