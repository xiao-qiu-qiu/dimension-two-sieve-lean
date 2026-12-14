import PrimeMeasure

/-! Uniform control of a square-root sieve step and the exponential tail recursion. -/

namespace TwoSieve
open Finset Real Strict

private theorem base_ratio_log {B t : ℝ} (hB : 0 < B) (ht : 0 ≤ t)
    (ht' : t ≤ 1 - 1/B) : -log (1-t) ≤ B*t := by
  have hden : 1 / B ≤ 1 - t := by linarith
  have hpos : 0 < 1-t := lt_of_lt_of_le (by positivity) hden
  have hinv : (1-t)⁻¹ ≤ B := by
    rw [← one_div, div_le_iff₀ hpos, mul_comm]
    exact (div_le_iff₀ hB).mp hden
  have heq : (1-t)⁻¹ - 1 = (1-t)⁻¹ * t := by field_simp; ring
  linarith only [one_sub_inv_le_log_of_pos hpos, heq, mul_le_mul_of_nonneg_right hinv ht]

/-- The square-root cutoff ratio stays bounded even for `2 ≤ w < 4`. -/
theorem base_V_ratio_uniform {B : ℝ} (hB : 2 ≤ B) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ w : ℝ, 2 ≤ w → ∀ g : ℕ → ℝ, Balanced B w g →
      V (primes (w ^ (1/2 : ℝ))) g ≤ D * V (primes w) g := by
  have hB0 : 0 < B := by linarith
  have h2 : 0 < log 2 := log_pos (by norm_num)
  let C := 2*log 2 + 2*B/log 2
  refine ⟨exp (B*C), one_le_exp_iff.mpr (by unfold C; positivity), fun w hw g hg => ?_⟩
  have hw0 : 0 < w := by linarith
  let u := max 2 (w ^ (1/2 : ℝ))
  have hu : 2 ≤ u := le_max_left _ _
  have huw : u ≤ w := by
    refine max_le hw ?_
    exact Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
  have he : primes (w ^ (1/2 : ℝ)) = primes u := by
    refine Subset.antisymm (prime_subset (le_max_right _ _)) ?_
    intro p hp
    obtain ⟨hr, hprime⟩ := mem_filter.mp hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    have hlt := Nat.lt_ceil.mp (mem_range.mp hr)
    have hpw := (lt_max_iff.mp hlt).resolve_left (not_lt.mpr hp2)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hpw), hprime⟩
  have hlog := log_le_log (by norm_num : (0 : ℝ) < 2) hu
  have hlu := h2.trans_le hlog
  have hle : log (log w / log u) ≤ log 2 := by
    refine log_le_log (div_pos (log_pos (by linarith)) hlu) ((div_le_iff₀ hlu).mpr ?_)
    have hh := log_le_log (rpow_pos_of_pos hw0 (1/2 : ℝ))
      (show w ^ (1/2 : ℝ) ≤ u from le_max_right _ _)
    rw [log_rpow hw0] at hh
    linarith
  have hsum : (∑ p ∈ band w u, g p) ≤ C := by
    have hb := (abs_le.mp (prime_band_bound hg hu huw le_rfl)).2
    unfold C
    linarith only [hb, hle, div_le_div_of_nonneg_left
      (show 0 ≤ 2*B by positivity) h2 hlog]
  have hv : 0 < V (primes u) g :=
    prod_pos fun p hp => sub_pos.mpr (good hB hg p (prime_subset huw hp)).2
  have hpos (p : ℕ) (hp : p ∈ band w u) := sub_pos.mpr (good hB hg p (mem_filter.mp hp).1).2
  have hband : 0 < V (band w u) g := prod_pos hpos
  have hlog_band : -log (V (band w u) g) ≤ B*C := by
    unfold V
    rw [log_prod (fun p hp => (hpos p hp).ne'), ← sum_neg_distrib]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum hB0.le)
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have hp' := hg.1 p (mem_filter.mp hp).1
    exact base_ratio_log hB0 hp'.1 (hp'.2.trans (min_le_right _ _))
  rw [he, split_V huw, ← log_le_log_iff hv (mul_pos (exp_pos _) (mul_pos hv hband)),
    log_mul (exp_pos _).ne' (mul_pos hv hband).ne', log_exp, log_mul hv.ne' hband.ne']
  linarith

/-- One large cutoff works for every later step of the dyadic recursion. -/
theorem base_tail_threshold {K D : ℝ} (hK : 0 < K) (hD : 1 ≤ D) :
    ∃ v₀ : ℝ, 2 ≤ v₀ ∧ ∀ v : ℝ, v₀ ≤ v →
      K * exp (-(v-1)) ≤ 1/2 ∧
      D * (exp (-(2*v)/2) + 2*K*exp (-(v-1))) ≤ exp (-v/2) := by
  let C := D * (1 + 2*K*exp 1)
  have hD0 : 0 < D := by linarith
  have hC : 0 < C := by unfold C; positivity
  refine ⟨max 2 (2*log C), le_max_left _ _, fun v hv => ?_⟩
  obtain ⟨hv2, hvC⟩ := max_le_iff.mp hv
  have he : C ≤ exp (v/2) := (log_le_iff_le_exp hC).mp (by linarith)
  have htail : C * exp (-v) ≤ exp (-v/2) := by
    refine (mul_le_mul_of_nonneg_right he (exp_pos (-v)).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  rw [show -(v-1) = 1 + -v by ring, show -(2*v)/2 = -v by ring, exp_add]
  constructor
  · have hsmall : 2*K*exp 1 ≤ C := by
      unfold C
      exact le_trans (by linarith : 2*K*exp 1 ≤ 1 + 2*K*exp 1)
        (le_mul_of_one_le_left (by positivity) hD)
    linarith only [mul_le_mul_of_nonneg_right hsmall (exp_pos (-v)).le, htail,
      exp_le_one_iff.mpr (show -v/2 ≤ 0 by linarith)]
  · unfold C at htail
    linarith only [htail]

end TwoSieve
