import Law
import LawDensity

namespace TwoSieve
open Real MeasureTheory Filter Set DimensionTwoSieve
open scoped Topology

noncomputable def q (μ : Measure ℝ) (v : ℝ) := A * μ.real (Iio v)

variable {μ : Measure ℝ}

theorem Law.diffuse (h : Law μ) : NullSingletonClass μ := by
  let _ := h.prob
  exact law_null_singletons h.support h.zero_mass h.convolution

theorem Law.cdf_deriv (h : Law μ) (v : ℝ) (hv : 0 < v) :
    HasDerivAt (fun x => μ.real (Iio x)) (2 * (μ.real (Iio v) - μ.real (Iio (v-2))) / v) v := by
  let _ := h.prob
  exact law_strict_cdf_deriv h.support h.zero_mass h.convolution hv

theorem Law.q_continuous (h : Law μ) : Continuous (q μ) := by
  let _ := h.prob
  let _ := h.diffuse
  exact continuous_const.mul (continuous_strict_cdf μ)

theorem Law.q_deriv (h : Law μ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (q μ) (2 * (q μ v - q μ (v-2)) / v) v := by
  unfold q
  convert (h.cdf_deriv v hv).const_mul A using 1
  ring

theorem Law.delay (h : Law μ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun x => q μ x / x^2) (-2 * q μ (v-2) / v^3) v := by
  convert (h.q_deriv hv).div ((hasDerivAt_id' v).pow 2) (pow_ne_zero _ hv.ne') using 1
  norm_num
  field_simp
  ring

theorem Law.q_limit (h : Law μ) {ι : Type*} {l : Filter ι} {w v : ι → ℝ} {b B : ℝ}
    (hv : Tendsto v l (𝓝 b)) (hw : Tendsto w l atTop)
    (g : ι → ℕ → ℝ) (hB : 2 ≤ B) (hg : ∀ᶠ i in l, Balanced B (w i) (g i)) :
    Tendsto (fun i => A * concentration (primes (w i)) (g i) (w i) (v i)) l
      (𝓝 (q μ b)) := by
  let _ := h.prob
  let _ := h.diffuse
  exact (concentration_limit h.support h.transform (μ.ae_ne b) hv hw g hB hg).const_mul A

end TwoSieve
