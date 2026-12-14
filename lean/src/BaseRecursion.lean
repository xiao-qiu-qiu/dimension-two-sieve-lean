import Admissible
import BaseFinite
import BaseRatio
import FirstFibre

/-! Uniform lower bound at large exponents by recursion on the square-root cutoff. -/

namespace TwoSieve
open Finset Real Strict

variable {B z v K D : ℝ}

private theorem base_small_cutoff (d : Sample) (hz : 1 < z) (hz' : z ≤ 2) (hv : 0 < v) :
    d.mainTerm z * ((1 - exp (-v/2))/A) - 2*d.budget z (z^v) ≤ d.sift z := by
  have he : primes z = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hpz := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hp).1)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem hp).two_le
    linarith
  have hem : ∅ ∈ moduli (primes z) (z^v) :=
    mem_moduli.mpr ⟨empty_subset _, by simpa using one_lt_rpow hz hv⟩
  have herr : |d.err ∅| ≤ d.budget z (z^v) := by
    unfold Sample.budget remainder
    simpa using single_le_sum (f := fun e : Factors => (3 : ℝ)^e.card * |d.err e|)
      (fun _ _ => by positivity) hem
  have hs : d.err ∅ = d.sift z - d.X := by
    classical
    simp [Sample.err, Sample.sift, he, density, survivors, intersectionMass]
  have hm : d.mainTerm z * ((1-exp (-v/2))/A) = d.X * (1-exp (-v/2)) := by
    simp only [Sample.mainTerm, he, V, prod_empty, mul_one]
    have hA := A_pos
    field_simp
  rw [hm]
  rw [hs] at herr
  linarith only [(abs_le.mp herr).1, d.budget_nonneg z (z^v), mul_nonneg d.hX (exp_pos (-v/2)).le]

private theorem base_selberg_upper (d : Sample) (hB : 2 ≤ B) (hz : 2 ≤ z)
    (hg : Balanced B z d.g) (hv : 0 < v) (hK : 0 < K)
    (ht : 1 - concentration (primes z) d.g z v ≤ K * exp (-v))
    (hs : K * exp (-v) ≤ 1/2) :
    d.sift z ≤ d.mainTerm z * ((1 + 2*K*exp (-v))/A) + d.budget z (z^v) := by
  have hz1 : 1 < z := by linarith
  have hsieve := upper_at_level d.s d.w d.hits d.hw (primes z)
    (fun _ hp => (prime_of_mem hp).one_le) d.g (good hB hg) d.X _ (one_lt_rpow hz1 (half_pos hv))
  rw [← rpow_mul_natCast (zero_lt_one.trans hz1).le] at hsieve
  norm_num at hsieve
  refine hsieve.trans (add_le_add_left ?_ _)
  have hr := concentration_reciprocal_tail hK.le ht hs
  have hc : 1 / concentration (primes z) d.g z v ≤ 1 + 2*K*exp (-v) := by linarith
  have hpos := hg.v_pos hB
  have hA := A_pos
  calc
    _ = (d.X * V (primes z) d.g) * (1 / concentration (primes z) d.g z v) := by
      unfold concentration
      rw [one_div, mul_inv]
      field_simp
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hc (mul_nonneg d.hX hpos.le)).trans_eq ?_
      unfold Sample.mainTerm
      field_simp

private theorem sqrt_ceil_lt (hz : 2 < z) : ⌈z ^ (1/2 : ℝ)⌉₊ < ⌈z⌉₊ := by
  have hn : 2 < ⌈z⌉₊ := Nat.lt_ceil.mpr (by simpa using hz)
  have hn' : (3 : ℝ) ≤ ⌈z⌉₊ := by exact_mod_cast (show 3 ≤ ⌈z⌉₊ by omega)
  have hp : 0 < z := by linarith
  have he : (z ^ (1/2 : ℝ))^2 = z := by
    rw [← rpow_mul_natCast hp.le]
    norm_num
  have hh : z ^ (1/2 : ℝ) ≤ ((⌈z⌉₊-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    nlinarith [Nat.le_ceil z, mul_nonneg (sub_nonneg.mpr hn') (show 0 ≤ (⌈z⌉₊ : ℝ) by positivity)]
  exact lt_of_le_of_lt (Nat.ceil_le.mpr hh) (by omega)

private theorem base_compare {X Y e f t : ℝ} (hX : 0 ≤ X) (hYX : Y ≤ D*X)
    (he : 0 ≤ e) (hf : 0 ≤ f) (ht : D * (e+f) ≤ t) :
    X * ((1-t)/A) ≤ Y * ((1-e)/A) - (Y-X) * ((1+f)/A) := by
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← sub_div]
  apply div_le_div_of_nonneg_right _ A_pos.le
  linarith only [mul_le_mul_of_nonneg_right hYX (add_nonneg he hf),
    mul_le_mul_of_nonneg_right ht hX, mul_nonneg hX hf]

private theorem base_sum_upper (d : Sample) (hB : 2 ≤ B) (hg : Balanced B z d.g)
    (hv : 2 ≤ v) (hK : 0 < K)
    (hK' : ∀ w : ℝ, 2 ≤ w → ∀ g : ℕ → ℝ, Balanced B w g → ∀ u : ℝ,
      1 - concentration (primes w) g w u ≤ K * exp (-u))
    (hs : K * exp (-(v-1)) ≤ 1/2) {y : ℝ} (hy : y ≤ z) :
    (∑ p ∈ band z y, (d.fibre p).sift p) ≤
      (d.mainTerm y - d.mainTerm z) * ((1+2*K*exp (-(v-1)))/A) +
        ∑ p ∈ band z y, (d.fibre p).budget p (z^v/p) := by
  rw [← d.fibre_main hB hg hy, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have hp' := (mem_filter.mp hp).1
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (prime_of_mem hp').two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hpz := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hp').1)
  have hgp : Balanced B p (d.fibre p).g := hg.restrict hpz.le
  refine (base_selberg_upper (d.fibre p) hB hp2 hgp (by linarith : 0 < v-1) hK
    (hK' p hp2 _ hgp (v-1)) hs).trans (add_le_add_right
      ((d.fibre p).budget_mono le_rfl ?_) _)
  rw [Real.rpow_sub hp0, Real.rpow_one]
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hp0.le hpz.le (by linarith)) hp0.le

/-- Uniform large-level lower estimate. The cutoff is strictly above one so that the
unit modulus contributes to the remainder even at the bottom of the recursion. -/
theorem base_recursion (hB : 2 ≤ B) :
    ∃ v₀ : ℝ, 2 ≤ v₀ ∧ ∀ v : ℝ, v₀ ≤ v → ∀ z : ℝ, 1 < z → ∀ d : Sample, Balanced B z d.g →
      d.mainTerm z * ((1-exp (-v/2))/A) - 2*d.budget z (z^v) ≤ d.sift z := by
  obtain ⟨K, hK, hK'⟩ := concentration_exp_tail_uniform hB
  obtain ⟨D, hD, hD'⟩ := base_V_ratio_uniform hB
  obtain ⟨v₀, hv₀, hth⟩ := base_tail_threshold hK hD
  refine ⟨v₀, hv₀, ?_⟩
  suffices aux : ∀ n : ℕ, ∀ v : ℝ, v₀ ≤ v → ∀ z : ℝ, 1 < z → ⌈z⌉₊ = n →
      ∀ d : Sample, Balanced B z d.g →
        d.mainTerm z * ((1-exp (-v/2))/A) - 2*d.budget z (z^v) ≤ d.sift z from
    fun v hv z hz => aux _ v hv z hz rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hv z hz hn d hg
    have hv2 := hv₀.trans hv
    rcases le_or_gt z 2 with hz2 | hz2
    · exact base_small_cutoff d hz hz2 (by linarith)
    let y := z ^ (1/2 : ℝ)
    have hy : 1 < y := one_lt_rpow hz (by norm_num)
    have hyz : y ≤ z := Real.rpow_le_self_of_one_le hz.le (by norm_num)
    have hyn : ⌈y⌉₊ < n := hn ▸ sqrt_ceil_lt hz2
    have hrec := ih _ hyn (2*v) (by linarith) y hy rfl d (hg.restrict hyz)
    have hpow : y ^ (2*v) = z ^ v := by
      unfold y
      rw [← Real.rpow_mul (zero_lt_one.trans hz).le]
      ring_nf
    rw [hpow] at hrec
    obtain ⟨hs, ht⟩ := hth v hv
    have hsum := base_sum_upper d hB hg hv2 hK hK' hs hyz
    have hratio : d.mainTerm y ≤ D*d.mainTerm z := by
      have hmul := mul_le_mul_of_nonneg_left (hD' z hz2.le d.g hg)
        (mul_nonneg A_pos.le d.hX)
      unfold Sample.mainTerm
      exact hmul.trans_eq (by ring)
    have hmain := base_compare (d.mainTerm_nonneg hB hg) hratio
      (exp_pos (-(2*v)/2)).le (show 0 ≤ 2*K*exp (-(v-1)) by positivity) ht
    have hb := d.fibre_budget_add hB hg hyz (z^v)
    have hnneg : 0 ≤ ∑ p ∈ band z y, (d.fibre p).budget p (z^v/p) :=
      sum_nonneg fun p _ => (d.fibre p).budget_nonneg _ _
    rw [d.fibre_sift hyz]
    linarith only [hrec, hsum, hmain, hb, hnneg]

end TwoSieve
