import QBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace TwoSieve
open Real MeasureTheory Filter Set
open scoped Topology

variable {μ : Measure ℝ}

private theorem exp_quotient_le (y : ℝ) (hy : 0 < y) :
    (exp y - 1) / y ≤ (1 + exp y) / 2 := by
  let F := fun x : ℝ => x + (x-2)*exp x
  have hd (x : ℝ) : HasDerivAt F (1 + (x-1) * exp x) x := by
    convert (hasDerivAt_id' x).add (((hasDerivAt_id' x).sub_const 2).mul (hasDerivAt_exp x)) using 1
    ring
  have hm : Monotone F := monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) fun x => by
    rw [(hd x).deriv]
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
    rw [exp_neg, inv_mul_cancel₀ (exp_pos x).ne'] at h
    linarith
  have h := hm hy.le
  simp only [F, exp_zero] at h
  rw [div_le_iff₀ hy]
  linarith

theorem Law.exp_moment_le (h : Law μ) : (∫ x, exp x ∂μ) ≤ exp 9 := by
  have he := h.transform (-1)
  simp only [neg_neg, one_mul] at he
  rw [he, exp_le_exp]
  have hi : IntervalIntegrable (fun y : ℝ => (1 + exp y) / 2) volume 0 2 :=
    (by fun_prop : Continuous (fun y : ℝ => (1 + exp y) / 2)).intervalIntegrable _ _
  have hk : IntervalIntegrable (fun y : ℝ => (exp y - 1) / y) volume 0 2 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hi ⊢
    have hm : Measurable (fun y : ℝ => (exp y - 1) / y) := by fun_prop
    refine hi.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [norm_eq_abs, abs_of_nonneg (div_nonneg
      (sub_nonneg.mpr (one_le_exp_iff.mpr hy.1.le)) hy.1.le)]
    exact exp_quotient_le y hy.1
  have hle := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0 : ℝ) ≤ 2)
    hk hi (fun y hy => exp_quotient_le y hy.1)
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add intervalIntegrable_const
    (continuous_exp.intervalIntegrable _ _), integral_exp, intervalIntegral.integral_const,
    smul_eq_mul, exp_zero] at hle
  have h2 : exp 2 ≤ 8 := by
    rw [show (2 : ℝ) = 1+1 by norm_num, exp_add]
    exact (mul_self_le_mul_self (exp_pos _).le exp_one_lt_d9.le).trans (by norm_num)
  linarith

theorem Law.q_tail_markov (h : Law μ) (u : ℝ) : 1 - q μ u / A ≤ exp (9-u) := by
  let _ := h.prob
  have hi : Integrable (fun x => exp x) μ := by simpa using h.integrable (-1)
  rw [q, mul_div_cancel_left₀ _ A_pos.ne', ← probReal_compl_eq_one_sub measurableSet_Iio,
    compl_Iio, exp_sub, le_div_iff₀ (exp_pos _)]
  calc
    _ = ∫ _x in Ici u, exp u ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in Ici u, exp x ∂μ := setIntegral_mono_on (integrable_const _) hi.integrableOn
      measurableSet_Ici fun _ hx => exp_le_exp.mpr hx
    _ ≤ ∫ x, exp x ∂μ := setIntegral_le_integral hi (Eventually.of_forall fun _ => (exp_pos _).le)
    _ ≤ exp 9 := h.exp_moment_le

private theorem exp_twenty_lower : (2.7 : ℝ)^20 ≤ exp 20 := by
  have he : exp 20 = exp 1 ^ 20 := by simp
  rw [he]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _

private theorem tail_comparison (h : Law μ) (v : ℝ) (hv : 30 ≤ v) :
    0 ≤ 2*v * (1/q μ (v-1) - 1/A) ∧
    2*v * (1/q μ (v-1) - 1/A) ≤ (exp 10 / 8) * (v * exp (-v)) := by
  have ha : 20 ≤ A := by
    have h₁ := exp_le_exp.mpr (show 1 ≤ 2*eulerMascheroniConstant by
      linarith [one_half_lt_eulerMascheroniConstant])
    unfold A
    linarith [exp_one_gt_d9]
  have hm := h.q_tail_markov (v-1)
  rw [show 9-(v-1) = 10-v by ring] at hm
  have hsmall : exp (10-v) ≤ 1/5 := by
    refine (exp_le_exp.mpr (by linarith : 10-v ≤ -20)).trans ?_
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [exp_twenty_lower])
  have hq : 16 ≤ q μ (v-1) := by
    have hq' : 4/5 ≤ q μ (v-1) / A := by linarith
    rw [le_div_iff₀ A_pos] at hq'
    linarith
  have hpos : 0 < q μ (v-1) := by linarith
  have hv0 : 0 ≤ v := by linarith
  refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr
    (one_div_le_one_div_of_le hpos (h.q_le_A _))), ?_⟩
  have hb : 1/q μ (v-1) - 1/A ≤ exp (10-v)/16 := by
    calc
      _ = (1-q μ (v-1)/A) / q μ (v-1) := by field_simp [A_pos]
      _ ≤ exp (10-v)/16 := (div_le_div_of_nonneg_right hm hpos.le).trans
        (div_le_div_of_nonneg_left (exp_pos _).le (by norm_num) hq)
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*v)).trans_eq ?_
  rw [sub_eq_add_neg, exp_add]
  ring

private theorem tail_majorant :
    IntegrableOn (fun v => (exp 10/8) * (v * exp (-v))) (Ioi (30 : ℝ)) ∧
    (∫ v in Ioi (30 : ℝ), (exp 10/8) * (v * exp (-v))) ≤ 1/10^8 := by
  have hi : IntegrableOn (fun v => v * exp (-v)) (Ioi (30 : ℝ)) := by
    have h : IntegrableOn (fun v => v * exp (-v)) (Ioi (0 : ℝ)) := by
      simpa [mul_comm, show (2 : ℝ) - 1 = 1 by norm_num] using
        GammaIntegral_convergent (by norm_num : (0 : ℝ) < 2)
    exact h.mono_set (Ioi_subset_Ioi (by norm_num))
  let F := fun v : ℝ => -(v * exp (-v) + exp (-v))
  have hd (v : ℝ) : HasDerivAt F (v * exp (-v)) v := by
    have he := (hasDerivAt_id' v).neg.exp
    convert (((hasDerivAt_id' v).mul he).add he).neg using 1
    simp only [Pi.neg_apply]
    ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    simpa [F] using ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
      (tendsto_pow_mul_exp_neg_atTop_nhds_zero 0)).neg
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, integral_Ioi_of_hasDerivAt_of_tendsto' (fun v _ => hd v) hi hlim]
  calc
    _ = (31/8) * (exp 10 * exp (-30)) := by unfold F; ring
    _ = (31/8) / exp 20 := by rw [← exp_add, show (10 : ℝ)+ -30 = -20 by norm_num, exp_neg]; ring
    _ ≤ _ := (div_le_iff₀ (exp_pos _)).mpr (by linarith [exp_twenty_lower])

theorem Law.base_tail (h : Law μ) :
    IntegrableOn (fun v => 2*v * (1/q μ (v-1) - 1/A)) (Ioi (30 : ℝ)) ∧
    (∫ v in Ioi (30 : ℝ), 2*v * (1/q μ (v-1) - 1/A)) ≤ 1/10^8 := by
  have hm : Measurable (fun v => 2*v * (1/q μ (v-1) - 1/A)) := by
    have hq := h.q_mono.measurable
    fun_prop
  have hpt := (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (30 : ℝ)))).mono
    (fun v hv => tail_comparison h v (le_of_lt hv))
  have hi := tail_majorant.1.mono' hm.aestronglyMeasurable (hpt.mono fun v hv => by
    rw [norm_eq_abs, abs_of_nonneg hv.1]
    exact hv.2)
  exact ⟨hi, (integral_mono_ae hi tail_majorant.1 (hpt.mono fun _ hv => hv.2)).trans tail_majorant.2⟩

end TwoSieve
