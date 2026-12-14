import BaseRecursion
import Transfer
import BaseTail

/-! The lower-envelope initial value at 30, obtained from the finite tail recursion. -/

namespace TwoSieve
open MeasureTheory Filter Real Set
open scoped Topology

variable {B v : ℝ} {μ : Measure ℝ}

private theorem base_q_inverse (h : Law μ) (hv : 50 ≤ v) :
    1 / q μ (v-1) ≤ (1 + 2*exp (10-v)) / A := by
  have hm := h.q_tail_markov (v-1)
  rw [show 9-(v-1) = 10-v by ring] at hm
  have hs : exp (10-v) ≤ 1/2 := by
    rw [show 10-v = -(v-10) by ring, exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (v-10)])
  have h0 : 0 < q μ (v-1) := h.q_pos (by linarith)
  have hq : 1/2 ≤ q μ (v-1) / A := by linarith
  have he : 1 - exp (10-v) ≤ q μ (v-1) / A := by linarith
  rw [le_div_iff₀ A_pos] at hq he
  rw [div_le_div_iff₀ h0 A_pos]
  linarith only [he, mul_le_mul_of_nonneg_left hq (exp_pos (10-v)).le]

private theorem base_exp_decay (hv : 50 ≤ v) :
    4*exp (-v) + 6*exp (10-v) ≤ exp (-v/2) := by
  have h₁ : exp (-v) ≤ exp (10-v) := exp_le_exp.mpr (by linarith)
  have h₂ : 10 ≤ exp (v/2-10) := by linarith [add_one_le_exp (v/2-10)]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (exp_pos (10-v)).le
  rw [← exp_add, show v/2-10 + (10-v) = -v/2 by ring] at h₃
  linarith

private theorem base_descend (h : Law μ) (hB : 2 ≤ B) (hv : 50 ≤ v)
    (hstart : LocalEstimate B (-1) (2*v) (-((1-exp (-(2*v)/2))/A))) :
    LocalEstimate B (-1) v (-((1-exp (-v/2))/A)) := by
  have hv0 : 0 < v := by linarith
  have hhit : LocalEstimate B (- -1) (v-1) ((1 + 2*exp (10-v))/A) := by
    rw [neg_neg]
    exact ((h.first_upper (by linarith : 0 < v-1)).weaken (base_q_inverse h hv)) B hB
  apply (LocalEstimate.transfer hB hv0 (by linarith : v ≤ 2*v) hstart hhit).weaken hB
  rw [mul_div_cancel_right₀ _ hv0.ne', show -(2*v)/2 = -v by ring]
  have ha := A_pos
  field_simp
  rw [← neg_div]
  linarith only [base_exp_decay hv]

private theorem base_local_far (h : Law μ) (hB : 2 ≤ B) (hv : 50 ≤ v) :
    LocalEstimate B (-1) v (-((1-exp (-v/2))/A)) := by
  obtain ⟨v₀, _, hbase⟩ := base_recursion hB
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (v₀/v) (show (1 : ℝ) < 2 by norm_num)
  have hlarge := (div_lt_iff₀ (by linarith : 0 < v)).mp hn
  clear hn
  induction n generalizing v with
  | zero =>
    rw [pow_zero, one_mul] at hlarge
    intro ε he
    refine ⟨2, by norm_num, 2, fun z hz d hg => ?_⟩
    have hs := hbase v hlarge.le z (by linarith) d hg
    linarith only [hs, mul_nonneg he.le (d.mainTerm_nonneg hB hg)]
  | succ n ih =>
    apply base_descend h hB hv
    rw [pow_succ, mul_assoc] at hlarge
    exact ih (by linarith) hlarge

theorem base_lower_far (hv : 50 ≤ v) : (1-exp (-v/2))/A ≤ lower v := by
  obtain ⟨μ,h⟩ := law_exists
  apply Admissible.le_lower
  exact fun _ hB => base_local_far h hB hv

private theorem base_integral_compare (h : Law μ) {b : ℝ} (hb : 30 ≤ b) :
    (∫ x in (30 : ℝ)..b, 2*x*upper (x-1)) ≤
      (b^2 - 900) * (1/A) + ∫ x in (30 : ℝ)..b, 2*x*(1/q μ (x-1) - 1/A) := by
  have hm : AntitoneOn (fun x => upper (x-1)) (Set.uIcc 30 b) := by
    rw [Set.uIcc_of_le hb]
    intro x hx y hy hxy
    exact upper_anti (show 0 < x-1 by linarith [hx.1])
      (show 0 < y-1 by linarith [hy.1]) (sub_le_sub_right hxy _)
  have hi : IntervalIntegrable (fun x => 2*x*upper (x-1)) volume 30 b :=
    hm.intervalIntegrable.continuousOn_mul (by fun_prop)
  have hi₁ : IntervalIntegrable (fun x => 2*x*(1/A)) volume 30 b :=
    (by fun_prop : Continuous (fun x : ℝ => 2*x*(1/A))).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun x => 2*x*(1/q μ (x-1) - 1/A)) volume 30 b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb]
    exact h.base_tail.1.mono_set (fun _ hx => hx.1)
  have hle := intervalIntegral.integral_mono_on hb hi (hi₁.add hi₂) (fun x hx => by
    have hu := h.upper_le (show 0 < x-1 by linarith [hx.1])
    linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*x by linarith [hx.1])])
  rw [intervalIntegral.integral_add hi₁ hi₂, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul, integral_id] at hle
  linarith only [hle]

private theorem base_at_infinity :
    Tendsto (fun b : ℝ => b^2 * exp (-b/2) / A) atTop (𝓝 0) := by
  have hb : Tendsto (fun b : ℝ => b/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have ht := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hb).const_mul (4 : ℝ)
  have he : Tendsto (fun b : ℝ => b^2 * exp (-b/2)) atTop (𝓝 0) := by
    rw [mul_zero] at ht
    refine ht.congr' (Eventually.of_forall fun b => ?_)
    simp only [Function.comp_apply, neg_div]
    ring
  simpa using he.div_const A

/-- Certified lower initial value at the top end of the grid. -/
theorem base_thirty : 900*(1/A) - 1/10^8 ≤ 900*lower 30 := by
  obtain ⟨μ,h⟩ := law_exists
  have ht := intervalIntegral_tendsto_integral_Ioi 30 h.base_tail.1
    (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
  have hlim := ((tendsto_const_nhds (x := 900*(1/A))).sub base_at_infinity).sub ht
  rw [sub_zero] at hlim
  refine le_trans (sub_le_sub_left h.base_tail.2 _) (le_of_tendsto hlim ?_)
  filter_upwards [eventually_ge_atTop (50 : ℝ)] with b hb
  have hb' : 30 ≤ b := by linarith
  have hlow := mul_le_mul_of_nonneg_left (base_lower_far hb) (sq_nonneg b)
  have hbu := buchstab_lower (by norm_num : (1 : ℝ) < 30) hb'
  have hi := base_integral_compare h hb'
  simp only [id_eq]
  simp only [div_eq_mul_inv] at hlow hi ⊢
  linarith only [hlow, hbu, hi]

end TwoSieve
