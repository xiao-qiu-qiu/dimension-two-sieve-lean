import StrictLevel
import Laplace
import WeakLaplace

namespace TwoSieve
open Finset Real Filter MeasureTheory DimensionTwoSieve
open scoped Topology

lemma log_cutoff (d : Factors) (hp : ∀ p ∈ d, 1 ≤ p) (w v : ℝ) (hw : 1 < w) :
    (∏ p ∈ d, (p : ℝ)) < w ^ (v / 2) ↔ (∑ p ∈ d, 2 * log p / log w) < v := by
  have hp' (p : ℕ) (h : p ∈ d) : 0 < (p : ℝ) := by exact_mod_cast hp p h
  have hw' := zero_lt_one.trans hw
  rw [← log_lt_log_iff (prod_pos hp') (rpow_pos_of_pos hw' _),
      log_prod (fun p h => (hp' p h).ne'), log_rpow hw', ← sum_div, ← mul_sum,
      div_lt_iff₀ (log_pos hw)]
  constructor <;> intro h <;> linarith

noncomputable def concentration (P : Factors) (g : ℕ → ℝ) (w v : ℝ) : ℝ :=
  V P g * normalizer (moduli P (w ^ (v / 2))) g

theorem concentration_limit {ι : Type*} {l : Filter ι} {w v : ι → ℝ} {b B : ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, 0 ≤ x)
    (he : ∀ t : ℝ, (∫ x, exp (-t*x) ∂μ) = exp (2 * ∫ y in (0 : ℝ)..2, (exp (-t*y)-1)/y))
    (hb : ∀ᵐ x ∂μ, x ≠ b) (hv : Tendsto v l (𝓝 b)) (hw : Tendsto w l atTop)
    (g : ι → ℕ → ℝ) (hB : 2 ≤ B) (hg : ∀ᶠ i in l, Balanced B (w i) (g i)) :
    Tendsto (fun i => concentration (primes (w i)) (g i) (w i) (v i)) l
      (𝓝 (μ.real (Set.Iio b))) := by
  let P := fun i => primes (w i)
  let a := fun i d => V (P i) (g i) * density (odds (g i)) d
  let y := fun i (d : Factors) => ∑ p ∈ d, 2 * log p / log (w i)
  have hlarge := hw.eventually (eventually_gt_atTop 1)
  have hn : ∀ᶠ i in l, (∑ d ∈ (P i).powerset, a i d) = 1 ∧
      ∀ d ∈ (P i).powerset, 0 ≤ a i d ∧ 0 ≤ y i d := by
    filter_upwards [hg,hlarge] with i hi hwi
    have good := Strict.good hB hi
    refine ⟨(bernoulli_moments (P i) (g i) (fun p => log p) (fun p h => (good p h).2)).1, ?_⟩
    intro d hd
    have hs := mem_powerset.mp hd
    refine ⟨mul_nonneg (prod_nonneg fun p h => sub_nonneg.mpr (good p h).2.le)
      (density_odds_nonneg _ _ fun p h => good p (hs h)), sum_nonneg fun p h => ?_⟩
    have hp : 1 ≤ (p : ℝ) := by exact_mod_cast (Strict.prime_of_mem (hs h)).one_le
    exact div_nonneg (mul_nonneg (by norm_num) (log_nonneg hp)) (log_pos hwi).le
  have hL (n : ℕ) : Tendsto (fun i => ∑ d ∈ (P i).powerset, a i d * exp (-(n : ℝ) * y i d)) l
      (𝓝 (∫ x, exp (-(n : ℝ)*x) ∂μ)) := by
    rw [he]
    refine (bernoulli_laplace_tendsto P g (C := B) (B := B) (by linarith) hw ?_ ?_ n).congr' ?_
    · filter_upwards [hg] with i hi p hp
      obtain ⟨hr,hp'⟩ := mem_filter.mp hp
      exact ⟨by exact_mod_cast hp'.two_le, Nat.lt_ceil.mp (mem_range.mp hr),
        (hi.1 p hp).1, (hi.1 p hp).2.trans (min_le_left _ _)⟩
    · filter_upwards [hg] with i hi u hu huz
      have eq : (P i).filter (fun p : ℕ => (p : ℝ) < u) = primes u := by
        ext p
        simp only [P, primes, mem_filter, mem_range, Nat.lt_ceil]
        exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans_le huz,h.2⟩,h.1⟩⟩
      rw [eq]
      exact hi.2 u hu huz
    · filter_upwards [hg] with i hi
      exact bernoulli_laplace_eq (P i) (g i) (fun p => 2 * log p / log (w i))
        (fun p h => (Strict.good hB hi p h).2) n
  refine (laplace_strict_cdf_tendsto (fun i => (P i).powerset) a y hμ hn hL hb hv).congr' ?_
  filter_upwards [hlarge] with i hi
  unfold concentration normalizer moduli
  rw [mul_sum]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext d
  simp only [mem_filter, P]
  refine and_congr_right fun hd => ?_
  exact (log_cutoff d (fun p h => (Strict.prime_of_mem (mem_powerset.mp hd h)).one_le)
    (w i) (v i) hi).symm

end TwoSieve
