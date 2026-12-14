import Trial
import CellTransfer

/-! The harmonic cell coefficient for the reciprocal term of a trial. -/

namespace TwoSieve
open MeasureTheory
noncomputable section

/-- Interpolate `l,m,r` at the three offsets `-h,0,h`. -/
def lin3 (h l m r x : ℝ) :=
  m + max (-x) 0 / h * (l-m) + max x 0 / h * (r-m)

def harmonicR (k l m r : ℝ) :=
  ((2*k+1)/l + 8*k/m + (2*k-1)/r)/(12*k)

variable {a b h l m r x : ℝ}

lemma lin3_mono (hh : 0 < h) (hlm : l ≤ m) (hmr : m ≤ r) :
    Monotone (lin3 h l m r) := by
  intro x y hxy
  unfold lin3
  exact add_le_add (add_le_add_right (mul_le_mul_of_nonpos_right
    (div_le_div_of_nonneg_right (max_le_max (neg_le_neg hxy) le_rfl) hh.le)
      (sub_nonpos.mpr hlm)) _)
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (max_le_max hxy le_rfl) hh.le) (sub_nonneg.mpr hmr))

lemma lin3_pos (hh : 0 < h) (hl : 0 < l) (hlm : l ≤ m) (hmr : m ≤ r) (hx : -h ≤ x) :
    0 < lin3 h l m r x := by
  apply lt_of_lt_of_le _ (lin3_mono hh hlm hmr hx)
  simp [lin3, max_eq_left hh.le, max_eq_right (neg_nonpos.mpr hh.le), hh.ne', hl]

private lemma reciprocal_line {u v t : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1 / (u + t * (v-u)) ≤ 1/u + t * (1/v-1/u) := by
  have hpos : 0 < u + t*(v-u) := by
    rw [show u + t*(v-u) = (1-t)*u+t*v by ring]
    rcases ht.eq_or_lt with h | h
    · simp [← h, hu]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') hu.le) (mul_pos h hv)
  field_simp
  linarith only [mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg (u-v))]

lemma lin3_reciprocal (hh : 0 < h) (hl : 0 < l) (hm : 0 < m) (hr : 0 < r)
    (hx : x ∈ Set.Icc (-h) h) :
    1 / lin3 h l m r x ≤ lin3 h (1/l) (1/m) (1/r) x := by
  unfold lin3
  rcases le_total x 0 with h | h
  · simp only [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_div, zero_mul, add_zero]
    exact reciprocal_line hm hl (div_nonneg (neg_nonneg.mpr h) hh.le)
      ((div_le_one hh).mpr (by linarith [hx.1]))
  · simp only [max_eq_left h, max_eq_right (neg_nonpos.mpr h), zero_div, zero_mul, add_zero]
    exact reciprocal_line hm hr (div_nonneg h hh.le) ((div_le_one hh).mpr hx.2)

namespace TrialCost

private lemma quad (a u x : ℝ) :
    (∫ t in (0:ℝ)..x, (a+t)*(u-t)) = a*u*x + (u-a)*x^2/2 - x^3/3 := by
  have eq (t : ℝ) : (a+t)*(u-t) = a*u + (u-a)*t - t^2 := by ring
  have hi : IntervalIntegrable (fun t => (u-a)*t) volume 0 x :=
    (by fun_prop : Continuous (fun t => (u-a)*t)).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun t : ℝ => t^2) volume 0 x :=
    (by fun_prop : Continuous (fun t : ℝ => t^2)).intervalIntegrable _ _
  simp_rw [eq]
  rw [intervalIntegral.integral_sub (intervalIntegrable_const.add hi) hj,
    intervalIntegral.integral_add intervalIntegrable_const hi, intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_const_mul, integral_id, integral_pow]
  ring

private lemma triangle (a : ℝ) {u h : ℝ} (hu : u ∈ Set.Icc (0:ℝ) h) :
    (∫ t in (0:ℝ)..h, (a+t)*max (u-t) 0) = a*u^2/2 + u^3/6 := by
  have hc : Continuous (fun t : ℝ => (a+t)*max (u-t) 0) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 u)
    (hc.intervalIntegrable u h)]
  have hleft : (∫ t in (0:ℝ)..u, (a+t)*max (u-t) 0) = ∫ t in (0:ℝ)..u, (a+t)*(u-t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hu.1] at ht
    dsimp only
    rw [max_eq_left (sub_nonneg.mpr ht.2)]
  have hright : (∫ t in u..h, (a+t)*max (u-t) 0) = ∫ _t in u..h, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hu.2] at ht
    dsimp only
    rw [max_eq_right (sub_nonpos.mpr ht.1), mul_zero]
  rw [hleft, hright, quad, intervalIntegral.integral_zero, add_zero]
  ring

private def tri (a u : ℝ) := a*u^2/2 + u^3/6

private def rect (a h u : ℝ) := (a*h+h^2/2)*u - (a*h^2/2+h^3/3)

private lemma tri_int (a h : ℝ) :
    (∫ u in (0:ℝ)..h, tri a u) = a*h^3/6+h^4/24 := by
  have hi : IntervalIntegrable (fun u => a*u^2/2) volume 0 h :=
    (by fun_prop : Continuous (fun u => a*u^2/2)).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun u : ℝ => u^3/6) volume 0 h :=
    (by fun_prop : Continuous (fun u : ℝ => u^3/6)).intervalIntegrable _ _
  unfold tri
  rw [intervalIntegral.integral_add hi hj, intervalIntegral.integral_div,
    intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  ring

private lemma rect_int (a h : ℝ) :
    (∫ u in (0:ℝ)..h, rect a h u) = -(h^4/12) := by
  have hi : IntervalIntegrable (fun u => (a*h+h^2/2)*u) volume 0 h :=
    (by fun_prop : Continuous (fun u => (a*h+h^2/2)*u)).intervalIntegrable _ _
  unfold rect
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma inner_linear (a h l m r : ℝ) {u : ℝ} (hu : u ∈ Set.Icc 0 h) :
    (∫ t in (0:ℝ)..h, (a+t)*lin3 h l m r (u-t)) =
      (a*h+h^2/2)*m + tri a u*((l+r-2*m)/h) - rect a h u*((l-m)/h) := by
  have eq (t : ℝ) : (a+t)*lin3 h l m r (u-t) =
      (a+t)*m + ((a+t)*max (u-t) 0)*((l+r-2*m)/h) - ((a+t)*(u-t))*((l-m)/h) := by
    unfold lin3
    rcases le_total (u-t) 0 with h' | h'
    · rw [max_eq_right h', max_eq_left (neg_nonneg.mpr h')]
      ring
    · rw [max_eq_left h', max_eq_right (neg_nonpos.mpr h')]
      ring
  have hi : IntervalIntegrable (fun t => (a+t)*m) volume 0 h :=
    (by fun_prop : Continuous (fun t => (a+t)*m)).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun t => ((a+t)*max (u-t) 0)*((l+r-2*m)/h)) volume 0 h :=
    (by fun_prop : Continuous (fun t => ((a+t)*max (u-t) 0)*((l+r-2*m)/h))).intervalIntegrable _ _
  have hk : IntervalIntegrable (fun t => ((a+t)*(u-t))*((l-m)/h)) volume 0 h :=
    (by fun_prop : Continuous (fun t => ((a+t)*(u-t))*((l-m)/h))).intervalIntegrable _ _
  simp_rw [eq]
  rw [intervalIntegral.integral_sub (hi.add hj) hk, intervalIntegral.integral_add hi hj,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, triangle a hu, quad,
    intervalIntegral.integral_add intervalIntegrable_const
      (show IntervalIntegrable (fun t : ℝ => t) volume 0 h from continuous_id.intervalIntegrable 0 h),
    intervalIntegral.integral_const, smul_eq_mul, integral_id]
  unfold tri rect
  ring

private lemma linear_average (ha : 0 < a) (hh : 0 < h) (hl : 0 < l) (hm : 0 < m) (hr : 0 < r) :
    (∫ u in (0:ℝ)..h, ∫ t in (0:ℝ)..h, (a+t)*lin3 h (1/l) (1/m) (1/r) (u-t)) =
      h * (h * (a+h/2)) * harmonicR ((2*a+h)/h) l m r := by
  let D := (1/l+1/r-2*(1/m))/h
  let E := (1/l-1/m)/h
  have hi : IntervalIntegrable (fun u => tri a u * D) volume 0 h :=
    (by unfold tri; fun_prop : Continuous (fun u => tri a u * D)).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun u => rect a h u * E) volume 0 h :=
    (by unfold rect; fun_prop : Continuous (fun u => rect a h u * E)).intervalIntegrable _ _
  trans ∫ u in (0:ℝ)..h, (a*h+h^2/2)*(1/m) + tri a u * D - rect a h u * E
  · refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hh.le] at hu
    exact inner_linear _ _ _ _ _ hu
  rw [intervalIntegral.integral_sub (intervalIntegrable_const.add hi) hj,
    intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, tri_int, rect_int]
  unfold harmonicR D E
  field_simp
  ring

private lemma weighted_average {f : ℝ → ℝ} (b : ℝ) (hh : 0 < h)
    (hf : AntitoneOn f (Set.Icc 0 h)) :
    (∫ u in (0:ℝ)..h, 2*(b+u+1)*f u) ≤
      (2*b+h+2) * ∫ u in (0:ℝ)..h, f u := by
  have hi : IntervalIntegrable f volume 0 h := by
    rw [← Set.uIcc_of_le hh.le] at hf
    exact hf.intervalIntegrable
  have hw : IntervalIntegrable (fun u => 2*(b+u+1)*f u) volume 0 h :=
    hi.continuousOn_mul (by fun_prop)
  have hc : IntervalIntegrable (fun u => (2*u-h)*f (h/2)) volume 0 h :=
    (by fun_prop : Continuous (fun u => (2*u-h)*f (h/2))).intervalIntegrable _ _
  have hm : h/2 ∈ Set.Icc (0:ℝ) h := ⟨by linarith, by linarith⟩
  have hcmp := intervalIntegral.integral_mono_on hh.le hw ((hi.const_mul (2*b+h+2)).add hc)
    (by
      intro u hu
      rcases le_total u (h/2) with ht | ht
      · linarith only [mul_nonneg (show 0 ≤ h-2*u by linarith)
          (sub_nonneg.mpr (hf hu hm ht))]
      · linarith only [mul_nonneg (show 0 ≤ 2*u-h by linarith)
          (sub_nonneg.mpr (hf hm hu ht))])
  have hu : IntervalIntegrable (fun u : ℝ => 2*u) volume 0 h :=
    (by fun_prop : Continuous (fun u : ℝ => 2*u)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi.const_mul _) hc, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_sub hu intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
    smul_eq_mul] at hcmp
  linarith only [hcmp]

variable {L : ℝ → ℝ}

private lemma inner_integrable (ha : 0 < a) (hh : 0 < h)
    (hL : MonotoneOn L (Set.Icc (-h) h)) (hp : ∀ t ∈ Set.Icc (-h) h, 0 < L t)
    {u : ℝ} (hu : u ∈ Set.Icc 0 h) :
    IntervalIntegrable (fun t => (a+t) / L (u-t)) volume 0 h := by
  have hsub (t : ℝ) (ht : t ∈ Set.Icc 0 h) : u-t ∈ Set.Icc (-h) h := by
    constructor <;> linarith [hu.1, hu.2, ht.1, ht.2]
  have hm : MonotoneOn (fun t => (a+t) / L (u-t)) (Set.uIcc 0 h) := by
    rw [Set.uIcc_of_le hh.le]
    intro x hx y hy hxy
    exact div_le_div₀ (by linarith [hy.1]) (by linarith) (hp _ (hsub y hy))
      (hL (hsub y hy) (hsub x hx) (sub_le_sub_left hxy _))
  exact hm.intervalIntegrable

private lemma inner_anti (ha : 0 < a) (hh : 0 < h)
    (hL : MonotoneOn L (Set.Icc (-h) h)) (hp : ∀ t ∈ Set.Icc (-h) h, 0 < L t) :
    AntitoneOn (fun u => ∫ t in (0:ℝ)..h, (a+t)/L (u-t)) (Set.Icc 0 h) := by
  intro u hu v hv huv
  refine intervalIntegral.integral_mono_on hh.le (inner_integrable ha hh hL hp hv)
    (inner_integrable ha hh hL hp hu) ?_
  intro t ht
  have hs (w : ℝ) (hw : w ∈ Set.Icc 0 h) : w-t ∈ Set.Icc (-h) h := by
    constructor <;> linarith [hw.1, hw.2, ht.1, ht.2]
  exact div_le_div_of_nonneg_left (by linarith [ht.1]) (hp _ (hs u hu))
    (hL (hs u hu) (hs v hv) (sub_le_sub_right huv _))

private lemma centered (ha : 0 < a) (hb : 0 ≤ b+1) (hh : 0 < h) (hl : 0 < l)
    (hlm : l ≤ m) (hmr : m ≤ r) (hL : MonotoneOn L (Set.Icc (-h) h))
    (hbound : ∀ t ∈ Set.Icc (-h) h, lin3 h l m r t ≤ L t) :
    (∫ u in (0:ℝ)..h, 2*(b+u+1)*(∫ t in (0:ℝ)..h, (a+t)/L (u-t))) ≤
      ((b+h+1)^2-(b+1)^2)*h*(a+h/2)*harmonicR ((2*a+h)/h) l m r := by
  have hm := hl.trans_le hlm
  have hr := hm.trans_le hmr
  have hp (t : ℝ) (ht : t ∈ Set.Icc (-h) h) : 0 < L t :=
    (lin3_pos hh hl hlm hmr ht.1).trans_le (hbound t ht)
  let f := fun u => ∫ t in (0:ℝ)..h, (a+t)/L (u-t)
  let g := fun u => ∫ t in (0:ℝ)..h, (a+t)*lin3 h (1/l) (1/m) (1/r) (u-t)
  have hf := inner_anti ha hh hL hp
  have hfi : IntervalIntegrable f volume 0 h := by
    rw [← Set.uIcc_of_le hh.le] at hf
    exact hf.intervalIntegrable
  have hgi : IntervalIntegrable g volume 0 h := by
    have hD : ∀ u ∈ Set.uIcc 0 h, g u = (a*h+h^2/2)*(1/m) +
        tri a u*((1/l+1/r-2*(1/m))/h) - rect a h u*((1/l-1/m)/h) := by
      rw [Set.uIcc_of_le hh.le]
      exact fun _ hu => inner_linear _ _ _ _ _ hu
    apply ContinuousOn.intervalIntegrable
    exact ContinuousOn.congr (f := fun u => (a*h+h^2/2)*(1/m) +
      tri a u*((1/l+1/r-2*(1/m))/h) - rect a h u*((1/l-1/m)/h))
      (by unfold tri rect; fun_prop) hD
  have hcmp : (∫ u in (0:ℝ)..h, f u) ≤ ∫ u in (0:ℝ)..h, g u := by
    refine intervalIntegral.integral_mono_on hh.le hfi hgi ?_
    intro u hu
    have hi : Continuous (fun t => (a+t)*lin3 h (1/l) (1/m) (1/r) (u-t)) := by
      unfold lin3
      fun_prop
    refine intervalIntegral.integral_mono_on hh.le (inner_integrable ha hh hL hp hu)
      (hi.intervalIntegrable _ _) ?_
    intro t ht
    have hs : u-t ∈ Set.Icc (-h) h := by constructor <;> linarith [hu.1, hu.2, ht.1, ht.2]
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left ((one_div_le_one_div_of_le (lin3_pos hh hl hlm hmr hs.1)
      (hbound _ hs)).trans (lin3_reciprocal hh hl hm hr hs)) (by linarith [ht.1])
  refine (weighted_average b hh hf).trans ((mul_le_mul_of_nonneg_left hcmp
    (show 0 ≤ 2*b+h+2 by linarith)).trans ?_)
  unfold g
  rw [linear_average ha hh hl hm hr]
  exact le_of_eq (by ring)

end TrialCost

/-- A monotone lower estimate dominating the three-point interpolant suffices. -/
theorem trial_cost_cell {L : ℝ → ℝ} (ha : 0 < a) (hb : 0 ≤ b+1) (hh : 0 < h)
    (hl : 0 < l) (hlm : l ≤ m) (hmr : m ≤ r)
    (hL : MonotoneOn L (Set.Icc (b-a-h) (b-a+h)))
    (hbound : ∀ s ∈ Set.Icc (b-a-h) (b-a+h), lin3 h l m r (s-(b-a)) ≤ L s) :
    (∫ u in b..(b+h), 2*(u+1)*(∫ t in a..(a+h), t / L (u-t))) ≤
      ((b+h+1)^2-(b+1)^2)*h*(a+h/2)*harmonicR ((2*a+h)/h) l m r := by
  let f := fun x => L (b-a+x)
  have hs (x : ℝ) (hx : x ∈ Set.Icc (-h) h) : b-a+x ∈ Set.Icc (b-a-h) (b-a+h) := by
    constructor <;> linarith [hx.1, hx.2]
  have hf : MonotoneOn f (Set.Icc (-h) h) :=
    fun x hx y hy hxy => hL (hs _ hx) (hs _ hy) (by linarith)
  have hm (x : ℝ) (hx : x ∈ Set.Icc (-h) h) : lin3 h l m r x ≤ f x := by
    simpa [f] using hbound _ (hs x hx)
  have shift (c : ℝ) (w : ℝ → ℝ) :
      (∫ x in c..(c+h), w x) = ∫ x in (0:ℝ)..h, w (c+x) := by
    rw [intervalIntegral.integral_comp_add_left, add_zero]
  refine le_trans (le_of_eq ?_) (TrialCost.centered ha hb hh hl hlm hmr hf hm)
  rw [shift b]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [shift a]
  refine congrArg (2*(b+u+1) * ·) (intervalIntegral.integral_congr fun t _ => ?_)
  dsimp only [f]
  rw [show b + u - (a + t) = b-a+(u-t) by ring]

/-- The harmonic coefficient of the three adjacent values in the trial cost. -/
theorem trial_cost_lin3 (ha : 0 < a) (hb : 0 ≤ b+1) (hh : 0 < h)
    (hl : 0 < l) (hlm : l ≤ m) (hmr : m ≤ r) :
    (∫ u in b..(b+h), 2*(u+1)*(∫ t in a..(a+h), t / lin3 h l m r (u-t-(b-a)))) ≤
      ((b+h+1)^2-(b+1)^2)*h*(a+h/2)*harmonicR ((2*a+h)/h) l m r :=
  trial_cost_cell (L := fun s => lin3 h l m r (s-(b-a))) ha hb hh hl hlm hmr
    (fun _ _ _ _ hxy => lin3_mono hh hlm hmr (sub_le_sub_right hxy _)) (fun _ _ => le_rfl)

end
end TwoSieve
