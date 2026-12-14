import FiniteDual
import OneFibre
import QInterpolation
import DualMoment

namespace TwoSieve
open Finset Real Strict

variable {B z u δ : ℝ} {P : Factors} {g φ : ℕ → ℝ}

private theorem concentration_upper (hB : 2 ≤ B) (hg : Balanced B z g) (u : ℝ) :
    A * concentration (primes z) g z u ≤ 26 := by
  have hle : concentration (primes z) g z u ≤ 1 := by
    unfold concentration normalizer
    rw [mul_sum]
    refine le_trans ?_ (bernoulli_moments (primes z) g (fun _ => 0)
      (fun p hp => (good hB hg p hp).2)).1.le
    refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e he _ => ?_
    exact mul_nonneg (hg.v_pos hB).le
      (density_odds_nonneg g e fun p hp => good hB hg p (mem_powerset.mp he hp))
  exact (mul_le_of_le_one_right A_pos.le hle).trans A_lt_26.le

private theorem dualM_bounds (hz : 1 < z) (hu9 : u ≤ 9) (hδ : 0 < δ)
    (hlarge : ∀ p ∈ P, z^δ ≤ p) (hφ : ∀ p ∈ P, 0 ≤ φ p ∧ φ p ≤ 1)
    (e : Factors) (he : e ∈ moduli (primes z) (z^(u/2))) :
    0 ≤ dualM P φ e ∧ dualM P φ e ≤ 9/δ := by
  rw [dualM, ← sum_filter]
  refine ⟨sum_nonneg fun p hp => (hφ p (mem_filter.mp hp).1).1, ?_⟩
  refine (sum_le_sum (fun p hp => (hφ p (mem_filter.mp hp).1).2)).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_one, show P.filter (fun p => p ∈ e) = e ∩ P by ext; simp [and_comm]]
  exact (marked_card hz hδ hlarge e he).trans (div_le_div_of_nonneg_right (by linarith) hδ.le)

private theorem dual_coeff_bound (I : Finset Factors) (M : Factors → ℝ) (Q Em : ℝ)
    (hn : 0 < normalizer I g) (hQ : 0 < Q) (hQ' : Q ≤ 26)
    (hg : ∀ e ∈ I, ∀ p ∈ e, 0 ≤ g p ∧ g p < 1)
    (hM : ∀ e ∈ I, 0 ≤ M e ∧ M e ≤ 9/δ)
    (he : Em = (∑ e ∈ I, M e * density (odds g) e) / normalizer I g) :
    ∀ e ∈ I, |1-Q*(M e-Em)| ≤ 1 + 26*9/δ := by
  have hden (e : Factors) (hi : e ∈ I) := density_odds_nonneg g e (hg e hi)
  have he0 : 0 ≤ Em := he.symm ▸ div_nonneg
    (sum_nonneg fun e hi => mul_nonneg (hM e hi).1 (hden e hi)) hn.le
  have heu : Em ≤ 9/δ := by
    rw [he, div_le_iff₀ hn, normalizer, mul_sum]
    exact sum_le_sum fun e hi => mul_le_mul_of_nonneg_right (hM e hi).2 (hden e hi)
  intro e hi
  have hdiff : |M e-Em| ≤ 9/δ := by
    obtain ⟨h₁,h₂⟩ := hM e hi
    rw [abs_le]
    constructor <;> linarith
  refine (abs_sub _ _).trans ?_
  rw [abs_one, abs_mul, abs_of_pos hQ, mul_div_assoc]
  exact add_le_add_right (mul_le_mul hQ' hdiff (abs_nonneg _) (by norm_num)) _

private theorem fibre_error_sum (d : Sample) (hz : 1 < z) (hu9 : u ≤ 9)
    (hB : 2 ≤ B) (hg : Balanced B z d.g) (hδ : 0 < δ) (hP : P ⊆ primes z)
    (hlarge : ∀ p ∈ P, z^δ ≤ p) :
    (∑ p ∈ P, (d.oneFibre p).budget z (z^u / p)) ≤ (9/δ) * d.budget z (z^u) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hu9 hδ.le)
    (d.budget_nonneg _ _))
  refine le_trans ?_ (marked_remainder hz hδ hP hlarge u d.err)
  exact le_of_eq (sum_congr rfl fun p hp => d.oneFibre_budget hB hg (hP hp) _)

private theorem restricted_remainder (d : Sample) (z Y : ℝ) :
    remainder (moduli (primes z) Y) (fun e =>
      intersectionMass d.s d.w (fun x => primes z ∩ d.hits x) e - d.X * density d.g e) =
      d.budget z Y := by
  unfold Sample.budget remainder Sample.err
  refine sum_congr rfl fun e he => ?_
  have hs := (mem_moduli.mp he).1
  simp [intersectionMass, subset_inter_iff, hs]

set_option maxHeartbeats 900000 in
theorem Sample.dual_bridge (d : Sample) (hz : 1 < z) (hu : 4 ≤ u) (hu9 : u ≤ 9)
    (hB : 2 ≤ B) (hg : Balanced B z d.g) (hδ : 0 < δ) (hP : P ⊆ primes z)
    (hlarge : ∀ p ∈ P, z^δ ≤ p) (hφ : ∀ p ∈ P, 0 ≤ φ p ∧ φ p ≤ 1)
    {L : ℕ → ℝ} {K ε : ℝ} (hL : ∀ p ∈ P, 0 < L p) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hs : ∀ p ∈ P, d.mainTerm z * d.g p * (L p - ε) - K * (d.oneFibre p).budget z (z^u / p) ≤
      mass d.s d.w (fun x => primes z ∩ d.hits x) {p}) :
    let C := 1 + 26*9/δ
    let Q := A * concentration (primes z) d.g z u
    d.sift z ≤ d.mainTerm z * ((1 + dualMoment z u d.g P φ 1)^2 / Q -
      dualMoment z u d.g P φ 2 - 2 * (∑ p ∈ P, d.g p * φ p) +
      (∑ p ∈ P, d.g p * φ p ^ 2 / L p) + (1+C)^2 * ε * (∑ p ∈ P, d.g p)) +
      (C^2 + (1+C)^2 * K * (9/δ)) * d.budget z (z^u) := by
  intro C Q
  let R := z^(u/2)
  let I := moduli (primes z) R
  let H := normalizer I d.g
  have hR : 1 < R := one_lt_rpow hz (by linarith)
  have hR2 : R^2 = z^u := by
    unfold R
    rw [← rpow_mul_natCast (zero_lt_one.trans hz).le]
    norm_num
  have hp (p : ℕ) (hi : p ∈ primes z) := (prime_of_mem hi).one_le
  have hgood := good hB hg
  have hmain := d.mainTerm_nonneg hB hg
  rcases d.hX.eq_or_lt with hx | hx
  · have hzero : d.mainTerm z = 0 := by simp [Sample.mainTerm, ← hx]
    have hbound := upper_at_level d.s d.w d.hits d.hw (primes z) hp d.g hgood d.X R hR
    rw [hR2, ← hx, zero_div, zero_add] at hbound
    have hle : d.sift z ≤ d.budget z (z^u) := by
      unfold Sample.budget Sample.err
      rw [← hx]
      exact hbound
    rw [hzero, zero_mul, zero_add]
    refine hle.trans (le_mul_of_one_le_left (d.budget_nonneg _ _) ?_)
    have hc : 1 ≤ C := le_add_of_nonneg_right (by positivity)
    exact (one_le_pow₀ hc).trans (le_add_of_nonneg_right (by positivity))
  have h0 : ∅ ∈ I := mem_moduli.mpr ⟨empty_subset _, by simpa using hR⟩
  have hgi (e : Factors) (hi : e ∈ I) (p : ℕ) (he : p ∈ e) :=
    hgood p ((mem_moduli.mp hi).1 he)
  have hn : 0 < H := zero_lt_one.trans_le (normalizer_ge_one I d.g h0 hgi)
  have hQeq : Q = A * V (primes z) d.g * H := (mul_assoc _ _ _).symm
  have hQ : 0 < Q := hQeq.symm ▸ mul_pos (mul_pos A_pos (hg.v_pos hB)) hn
  have ht : d.mainTerm z = d.X * Q/H := by
    rw [hQeq, Sample.mainTerm]
    field_simp
  let M := dualM P φ
  let E := fun n : ℕ => (∑ e ∈ I, M e ^ n * density (odds d.g) e) / H
  have he : E 1 = (∑ e ∈ I, M e * density (odds d.g) e) / H := by simp [E]
  have hc := dual_coeff_bound I M Q (E 1) hn hQ (concentration_upper hB hg u) hgi
    (dualM_bounds hz hu9 hδ hlarge hφ) he
  have hmoment (n : ℕ) : Q * E n = dualMoment z u d.g P φ n := by
    unfold E
    rw [hQeq, mul_assoc, mul_div_cancel₀ _ hn.ne']
    rfl
  let err := fun p : ℕ => d.mainTerm z * ε * d.g p + K * (d.oneFibre p).budget z (z^u / p)
  have herr (p : ℕ) (hi : p ∈ P) : 0 ≤ err p :=
    add_nonneg (mul_nonneg (mul_nonneg hmain hε) (hgood p (hP hi)).1)
      (mul_nonneg hK ((d.oneFibre p).budget_nonneg _ _))
  have hcharge (p : ℕ) (hi : p ∈ P) : d.mainTerm z * d.g p * L p - err p ≤
      mass d.s d.w (fun x => primes z ∩ d.hits x) {p} := by
    unfold err
    exact le_trans (le_of_eq (by ring)) (hs p hi)
  have hy := moduli_union (primes z) hp R hR
  rw [hR2] at hy
  have h := finite_dual d.s d.w (fun x => primes z ∩ d.hits x) I (moduli (primes z) (z^u))
    P d.g φ L err M Q d.X (d.mainTerm z) C (E 1) (E 2) d.hw
    (moduli_down (primes z) hp R) h0 hgi (fun p hi => (hgood p (hP hi)).1) hy
    (fun _ _ => rfl) he rfl hQ hx ht hc hL herr hcharge
  have hempty : mass d.s d.w (fun x => primes z ∩ d.hits x) ∅ = d.sift z := by
    classical
    simp [mass, Sample.sift, survivors, disjoint_iff_inter_eq_empty]
  rw [hempty, restricted_remainder, hmoment, hmoment] at h
  have hsum : (∑ p ∈ P, err p) ≤
      d.mainTerm z * ε * (∑ p ∈ P, d.g p) + K * ((9/δ) * d.budget z (z^u)) := by
    unfold err
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (fibre_error_sum d hz hu9 hB hg hδ hP hlarge) hK) _
  refine h.trans (le_trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hsum (sq_nonneg (1+C))) _) ?_)
  exact le_of_eq (by ring)

end TwoSieve
