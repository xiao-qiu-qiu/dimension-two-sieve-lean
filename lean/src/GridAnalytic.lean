import GridStep
import QInterpolation

/-! Analytic justification of the integer recurrence for the concentration law. -/

namespace TwoSieve.Grid
open MeasureTheory Set

variable {μ : Measure ℝ}

noncomputable def scaled (μ : Measure ℝ) (R m k : ℕ) : ℝ :=
  if k = 0 then 2*(m : ℝ) else 2*(m : ℝ) * (q μ ((k : ℝ)/R) / ((k : ℝ)/R)^2)

private theorem affine_primitive (C D : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun v => (C + 2*D*v)/v^2) ((-2/x^3)*(C + D*x)) x := by
  have hnum := (hasDerivAt_const_mul (x := x) (2*D)).const_add C
  convert hnum.div ((hasDerivAt_id' x).pow 2) (pow_ne_zero _ hx.ne') using 1
  norm_num
  field_simp
  ring

/-- Subtracting the affine primitive leaves a weighted mean of the interpolation error. -/
private theorem cell_mean (h : Law μ) {a b : ℝ} (ha : 0 < a) (hab : a < b) (C D : ℝ) :
    ∃ c ∈ Ioo a b,
      (q μ a / a^2 - q μ b / b^2) * (a^2*b^2) -
        (b-a) * (b*(C+D*a) + a*(C+D*b)) =
      (b^2-a^2) * (q μ (c-2) - (C+D*c)) := by
  let f := fun x => q μ x / x^2 - (C + 2*D*x)/x^2
  let g := fun x : ℝ => 1 / x^2
  let e := fun x => q μ (x-2) - (C+D*x)
  have hf (x : ℝ) (hx : 0 < x) : HasDerivAt f ((-2/x^3)*e x) x := by
    apply ((h.delay hx).sub (affine_primitive C D hx)).congr_deriv
    unfold e
    ring
  have hg (x : ℝ) (hx : 0 < x) : HasDerivAt g (-2/x^3) x := by
    simpa only [mul_zero, zero_mul, add_zero, mul_one, g] using affine_primitive 1 0 hx
  obtain ⟨c, hc, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f (fun x => (-2/x^3)*e x) hab
    (fun x hx => (hf x (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hf x (ha.trans hx.1)) g (fun x => -2/x^3)
    (fun x hx => (hg x (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hg x (ha.trans hx.1))
  have hc0 := ha.trans hc.1
  have hb := ha.trans hab
  rw [mul_comm (-2/c^3), ← mul_assoc] at he
  have he' := mul_right_cancel₀ (show (-2 : ℝ)/c^3 ≠ 0 by positivity) he
  refine ⟨c, hc, ?_⟩
  change _ = (b^2-a^2) * e c
  have hmean : (f a - f b) * (a^2*b^2) = (b^2-a^2) * e c := by
    rw [← neg_sub, ← he']
    dsimp only [g]
    field_simp
    ring
  rw [← hmean]
  dsimp only [f]
  field_simp
  ring

theorem cell_bound (h : Law μ) {a b : ℝ} (ha : 2 ≤ a) (hab : a < b) :
    |(q μ a / a^2 - q μ b / b^2) * (a^2*b^2) - (b-a) * (b*q μ (a-2) + a*q μ (b-2))| ≤
      (b^2-a^2) * ((b-a)^2 / 2) := by
  let C := (b*q μ (a-2) - a*q μ (b-2))/(b-a)
  let D := (q μ (b-2) - q μ (a-2))/(b-a)
  have hp := sub_pos.mpr hab
  have h₁ : C + D*a = q μ (a-2) := by unfold C D; field_simp; ring
  have h₂ : C + D*b = q μ (b-2) := by unfold C D; field_simp; ring
  obtain ⟨c, hc, he⟩ := cell_mean h (by linarith : 0 < a) hab C D
  rw [h₁, h₂] at he
  have he' := h.q_interpolation (show 0 ≤ a-2 by linarith) (sub_lt_sub_right hab 2)
    (show c-2 ∈ Icc (a-2) (b-2) from ⟨by linarith [hc.1], by linarith [hc.2]⟩)
  rw [show b-2-(a-2) = b-a by ring, show
    ((b-2-(c-2))*q μ (a-2) + (c-2-(a-2))*q μ (b-2))/(b-a) = C + D*c by
      unfold C D; ring] at he'
  have hn : 0 ≤ b^2-a^2 := by nlinarith
  rw [he, abs_mul, abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left he' hn

theorem scaled_initial (h : Law μ) {R : ℕ} (hR : 0 < R) (m k : ℕ) (hk : k ≤ 2*R) :
    scaled μ R m k = 2*(m : ℝ) := by
  unfold scaled
  split_ifs with hk0
  · rfl
  have hR' : 0 < (R : ℝ) := by positivity
  have hp : 0 < (k : ℝ) / R := by positivity
  have hx : (k : ℝ) / R ≤ 2 := (div_le_iff₀ hR').mpr (by exact_mod_cast hk)
  rw [h.q_initial hp.le hx, div_self (pow_ne_zero _ hp.ne'), mul_one]

theorem scaled_mul_sq (h : Law μ) {R : ℕ} (hR : 0 < R) (m k : ℕ) :
    scaled μ R m k * (k : ℝ)^2 = 2*(m : ℝ) * R^2 * q μ ((k : ℝ)/R) := by
  by_cases hk : k = 0
  · simp [hk, h.q_zero le_rfl]
  rw [scaled, ite_eq_right hk]
  field_simp

private theorem rescale {r i : ℝ} (hr : 0 < r) (u v l t m : ℝ)
    (hm : 0 ≤ m)
    (h : |(u-v)*((i/r)^2*((i+1)/r)^2) - ((i+1)/r-i/r)*((i+1)/r*l + i/r*t)| ≤
      (((i+1)/r)^2-(i/r)^2)*(((i+1)/r-i/r)^2/2)) :
    |(2*m*u-2*m*v)*(i^2*(i+1)^2) - ((i+1)*(2*m*r^2*l) + i*(2*m*r^2*t))| ≤ (2*i+1)*m := by
  have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*m*r^4 by positivity)
  rw [← abs_of_nonneg (show 0 ≤ 2*m*r^4 by positivity), ← abs_mul] at ht
  rw [abs_of_nonneg (show 0 ≤ 2*m*r^4 by positivity)] at ht
  convert ht using 1
  · congr 1
    field_simp
    ring
  · field_simp
    ring

theorem scaled_cell (h : Law μ) {R m i : ℕ} (hR : 0 < R) (hi : 2*R ≤ i) :
    0 ≤ scaled μ R m (i+1) ∧ scaled μ R m (i+1) ≤ scaled μ R m i ∧
      CellError i (i-2*R) m (scaled μ R m) := by
  have hi0 : 0 < i := by omega
  have hr : 0 < (R : ℝ) := by positivity
  let a := (i : ℝ) / R
  let b := ((i : ℝ)+1) / R
  let j := i-2*R
  have ha : 2 ≤ a := (le_div_iff₀ hr).mpr (by exact_mod_cast hi)
  have ha0 : 0 < a := by linarith
  have hab : a < b := div_lt_div_of_pos_right (by linarith) hr
  have hx : scaled μ R m i = 2*(m : ℝ)*(q μ a / a^2) := by
    rw [scaled, ite_eq_right hi0.ne']
  have hy : scaled μ R m (i+1) = 2*(m : ℝ)*(q μ b / b^2) := by
    simp only [scaled, Nat.succ_ne_zero, ite_false, Nat.cast_add, Nat.cast_one, b]
  refine ⟨?_, ?_, ?_⟩
  · rw [hy]
    exact mul_nonneg (by positivity) (div_nonneg (q_nonneg _ _) (sq_nonneg _))
  · have hanti : AntitoneOn (fun x => q μ x / x^2) (Ioi 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
      · exact fun _ hx => (h.delay hx).continuousAt.continuousWithinAt
      · exact fun _ hx => (h.delay (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx0 : 0 < x := interior_subset hx
        rw [(h.delay hx0).deriv]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
          (q_nonneg _ _)) (by positivity)
    rw [hx, hy]
    exact mul_le_mul_of_nonneg_left (hanti ha0 (ha0.trans hab) hab.le) (by positivity)
  · have hj : (j : ℝ) / R = a-2 := by
      unfold j a
      rw [Nat.cast_sub hi, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
    have hj' : ((j+1 : ℕ) : ℝ) / R = b-2 := by
      unfold j b
      rw [Nat.cast_add, Nat.cast_sub hi, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      field_simp
      ring
    have hl := scaled_mul_sq h hR m j
    have ht := scaled_mul_sq h hR m (j+1)
    rw [hj] at hl
    rw [hj', Nat.cast_add, Nat.cast_one] at ht
    unfold CellError
    rw [hx, hy, mul_assoc _ (scaled μ R m j), mul_assoc _ (scaled μ R m (j+1)), hl, ht]
    exact rescale hr _ _ _ _ _ (by positivity) (cell_bound h ha hab)

theorem ValidTrace.encloses_scaled {R m n : ℕ} {t : ℕ → Bounds}
    (ht : ValidTrace R m n t) (h : Law μ) (hR : 0 < R) :
    ∀ k ≤ n, Encloses (t k) (scaled μ R m k) :=
  ht.encloses hR _ (scaled_initial h hR m) (fun _ hi _ => scaled_cell h hR hi)

end TwoSieve.Grid
