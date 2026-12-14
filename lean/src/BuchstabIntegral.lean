import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Passing from endpoint bounds to the Buchstab integrals by bisection. -/

open MeasureTheory

namespace TwoSieve

variable {a b : ℝ} {F G : ℝ → ℝ}

private lemma buchstab_integrable (hab : a ≤ b) (hF : AntitoneOn F (Set.Icc (a-1) (b-1))) :
    IntervalIntegrable (fun x => 2*x*F (x-1)) volume a b := by
  have hf : AntitoneOn (fun x => F (x-1)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro x hx y hy hxy
    have hsub (z : ℝ) (hz : z ∈ Set.Icc a b) : z - 1 ∈ Set.Icc (a-1) (b-1) :=
      ⟨sub_le_sub_right hz.1 _, sub_le_sub_right hz.2 _⟩
    exact hF (hsub x hx) (hsub y hy) (sub_le_sub_right hxy _)
  exact hf.intervalIntegrable.continuousOn_mul (by fun_prop)

private lemma buchstab_mesh (ha : 0 < a) (hab : a ≤ b)
    (hF : AntitoneOn F (Set.Icc (a-1) (b-1)))
    (hstep : ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b →
      t^2 * G t - (t^2 - s^2) * F (s-1) ≤ s^2 * G s)
    {h : ℝ} (hh : 0 < h) (n : ℕ) (hlen : b-a ≤ 2^n * h) :
    b^2 * G b - (∫ x in a..b, 2*x*F (x-1)) ≤
      a^2 * G a + 2*b*(F (a-1) - F (b-1))*h := by
  induction n generalizing a b with
  | zero =>
    rw [pow_zero, one_mul] at hlen
    have hsub (x : ℝ) (hx : x ∈ Set.Icc a b) : x - 1 ∈ Set.Icc (a-1) (b-1) :=
      ⟨sub_le_sub_right hx.1 _, sub_le_sub_right hx.2 _⟩
    have hright := hsub b ⟨hab, le_rfl⟩
    have hdiff := sub_nonneg.mpr (hF (hsub a ⟨le_rfl, hab⟩) hright (sub_le_sub_right hab 1))
    have hconst : IntervalIntegrable (fun x => 2*x*F (b-1)) volume a b :=
      (by fun_prop : Continuous (fun x => 2*x*F (b-1))).intervalIntegrable _ _
    have hint := intervalIntegral.integral_mono_on hab hconst (buchstab_integrable hab hF)
      (fun x hx => mul_le_mul_of_nonneg_left (hF (hsub x hx) hright (sub_le_sub_right hx.2 _))
        (mul_nonneg (by norm_num) (ha.le.trans hx.1)))
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      integral_id] at hint
    have hsq : b^2 - a^2 ≤ 2*b*h := by
      nlinarith only [mul_le_mul_of_nonneg_left hlen (ha.le.trans hab), sq_nonneg (b-a)]
    linarith only [hint, hstep a b le_rfl hab le_rfl, mul_le_mul_of_nonneg_right hsq hdiff]
  | succ n ih =>
    let m := (a+b)/2
    have ham : a ≤ m := by unfold m; linarith
    have hmb : m ≤ b := by unfold m; linarith
    have hl := hF.mono (Set.Icc_subset_Icc le_rfl (sub_le_sub_right hmb 1))
    have hr := hF.mono (Set.Icc_subset_Icc (sub_le_sub_right ham 1) le_rfl)
    rw [pow_succ] at hlen
    have hleft := ih ha ham hl (fun s t hs hst ht => hstep s t hs hst (ht.trans hmb))
      (by unfold m; linarith only [hlen])
    have hright := ih (ha.trans_le ham) hmb hr
      (fun s t hs hst ht => hstep s t (ham.trans hs) hst ht)
      (by unfold m; linarith only [hlen])
    have hf : F (m-1) ≤ F (a-1) := hl ⟨le_rfl, sub_le_sub_right ham _⟩
      ⟨sub_le_sub_right ham _, le_rfl⟩ (sub_le_sub_right ham _)
    have hcomp := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmb (sub_nonneg.mpr hf)) hh.le
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (buchstab_integrable ham hl) (buchstab_integrable hmb hr)]
    linarith only [hleft, hright, hcomp]

/-- An antitone upper envelope in each local lower estimate gives an integral lower bound. -/
theorem buchstab_integral_lower (ha : 0 < a) (hab : a ≤ b)
    (hF : AntitoneOn F (Set.Icc (a-1) (b-1)))
    (hstep : ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b →
      t^2 * G t - (t^2 - s^2) * F (s-1) ≤ s^2 * G s) :
    b^2 * G b - (∫ x in a..b, 2*x*F (x-1)) ≤ a^2 * G a := by
  by_contra! hlt
  obtain ⟨h, hh, hsmall⟩ := exists_pos_mul_lt (sub_pos.mpr hlt) (2*b*(F (a-1) - F (b-1)))
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((b-a)/h) (show (1 : ℝ) < 2 by norm_num)
  have he := buchstab_mesh ha hab hF hstep hh n ((div_lt_iff₀ hh).mp hn).le
  linarith only [he, hsmall]

/-- The upper estimate follows from the lower estimate by reversing both signs. -/
theorem buchstab_integral_upper (ha : 0 < a) (hab : a ≤ b)
    (hF : MonotoneOn F (Set.Icc (a-1) (b-1)))
    (hstep : ∀ s t : ℝ, a ≤ s → s ≤ t → t ≤ b →
      s^2 * G s ≤ t^2 * G t - (t^2 - s^2) * F (s-1)) :
    a^2 * G a ≤ b^2 * G b - (∫ x in a..b, 2*x*F (x-1)) := by
  have h := buchstab_integral_lower (F := fun x => -F x) (G := fun x => -G x) ha hab
    (fun _ hx _ hy hxy => neg_le_neg (hF hx hy hxy))
    (fun s t hs hst ht => by linarith only [hstep s t hs hst ht])
  simp only [mul_neg, intervalIntegral.integral_neg] at h
  linarith only [h]

end TwoSieve
