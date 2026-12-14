import MomentApprox

namespace TwoSieve
open Finset Filter Real MeasureTheory Strict
open scoped Topology
noncomputable section

variable {μ : Measure ℝ} {B z u δ η : ℝ} {g : ℕ → ℝ} {P : Factors} {φ : ℕ → ℝ}

private lemma compare_forced (hB : 2 ≤ B) (hg : Balanced B z g) (hz : 1 < z)
    {D : Factors} (hd : D ⊆ primes z) (hs : ∑ p ∈ D, g p ≤ 2*η)
    (hc : ∀ t ∈ Set.Icc (u-4) u, |A * concentration (primes z) g z t - q μ t| ≤ η)
    (v : ℝ) (hv : v = u - ∑ p ∈ D, 2 * log p / log z) (hr : v ∈ Set.Icc (u-4) u) :
    |forced z u g D - density g D * q μ v| ≤ density g D * ((2*A+1)*η) := by
  have h0 : 0 ≤ density g D := prod_nonneg fun p hp => (hg.1 p (hd hp)).1
  have he := force_bound hB hg hz D hd u
  rw [← hv] at he
  have hdiff : |density g D * (A * concentration (primes z) g z v) - density g D * q μ v| ≤
      density g D * η := by
    rw [← mul_sub, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (hc v hr) h0
  refine (abs_sub_le _ (density g D * (A * concentration (primes z) g z v)) _).trans
    ((add_le_add he hdiff).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs A_pos.le) h0]

def onePrimeSum (μ : Measure ℝ) (z u : ℝ) (g : ℕ → ℝ) (P : Factors)
    (φ : ℕ → ℝ) (n : ℕ) :=
  ∑ p ∈ P, g p * (φ p ^ n * q μ (u - 2*loc z p))

def pairPrimeSum (μ : Measure ℝ) (z u : ℝ) (g : ℕ → ℝ) (P : Factors)
    (φ : ℕ → ℝ) :=
  ∑ p ∈ P, ∑ r ∈ P, g p * g r * (φ p * φ r * q μ (u - 2*loc z p - 2*loc z r))

private lemma single_err (hB : 2 ≤ B) (hg : Balanced B z g) (hz : 1 < z)
    (hp : P ⊆ primes z) (he : 0 < η) (hs : ∀ p ∈ P, g p ≤ η)
    (hc : ∀ t ∈ Set.Icc (u-4) u, |A * concentration (primes z) g z t - q μ t| ≤ η)
    (hφ : ∀ p ∈ P, 0 ≤ φ p ∧ φ p ≤ 1) (n : ℕ) :
    |(∑ p ∈ P, φ p ^ n * forced z u g {p}) - onePrimeSum μ z u g P φ n| ≤
      (∑ p ∈ P, g p) * ((2*A+1)*η) := by
  unfold onePrimeSum
  rw [← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p h => ?_)
  have hl := loc_range hz (hp h)
  have hh := compare_forced hB hg hz (D := {p}) (singleton_subset_iff.mpr (hp h))
    (by rw [sum_singleton]; linarith [hs p h]) hc (u - 2*loc z p) (by simp [loc_eq])
    ⟨by linarith [hl.2], by linarith [hl.1]⟩
  simp only [density, prod_singleton] at hh
  rw [mul_left_comm (g p), ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg (hφ p h).1 n)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (hφ p h).1 (hφ p h).2)).trans hh

private lemma pair_err (hB : 2 ≤ B) (hg : Balanced B z g) (hz : 1 < z)
    (hp : P ⊆ primes z) (he : 0 < η) (hs : ∀ p ∈ P, g p ≤ η)
    (hc : ∀ t ∈ Set.Icc (u-4) u, |A * concentration (primes z) g z t - q μ t| ≤ η)
    (hφ : ∀ p ∈ P, 0 ≤ φ p ∧ φ p ≤ 1) (hm : Law μ) :
    |(∑ p ∈ P, ∑ r ∈ P, if p = r then 0 else φ p*φ r*forced z u g {p,r}) -
      pairPrimeSum μ z u g P φ| ≤
      (∑ p ∈ P, g p)^2 * ((2*A+1)*η) + (∑ p ∈ P, g p) * (A*η) := by
  let e := (2*A+1)*η
  have ha := A_pos
  have he0 : 0 ≤ e := by unfold e; positivity
  unfold pairPrimeSum
  rw [← sum_sub_distrib, sq, mul_assoc, sum_mul, sum_mul, sum_mul, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p h => ?_)
  have hg0 := (hg.1 p (hp h)).1
  have hpφ := hφ p h
  have hd : g p * (A*η) = ∑ r ∈ P, if p = r then g p * (A*η) else 0 := by simp [h]
  rw [hd, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
  have hrφ := hφ r hr
  have hφ₀ := mul_nonneg hpφ.1 hrφ.1
  have hφ₁ := (mul_le_of_le_one_left hrφ.1 hpφ.2).trans hrφ.2
  by_cases hpr : p = r
  · subst r
    rw [ite_eq_left rfl, ite_eq_left rfl, zero_sub, abs_neg, abs_of_nonneg
      (mul_nonneg (mul_nonneg hg0 hg0) (mul_nonneg hφ₀ (q_nonneg _ _)))]
    refine le_add_of_nonneg_of_le (mul_nonneg hg0 (mul_nonneg hg0 he0)) ?_
    rw [mul_assoc (g p)]
    refine mul_le_mul_of_nonneg_left ?_ hg0
    rw [mul_comm A]
    exact mul_le_mul (hs p h) ((mul_le_of_le_one_left (q_nonneg _ _) hφ₁).trans
      (hm.q_le_A _)) (mul_nonneg hφ₀ (q_nonneg _ _)) he.le
  · have hl := loc_range hz (hp h)
    have hr' := loc_range hz (hp hr)
    have hh := compare_forced hB hg hz (D := {p,r})
      (insert_subset_iff.mpr ⟨hp h,singleton_subset_iff.mpr (hp hr)⟩)
      (by simp [hpr]; linarith [hs p h, hs r hr]) hc (u - 2*loc z p - 2*loc z r)
      (by simp [hpr, loc_eq, sub_sub])
      ⟨by linarith [hl.2,hr'.2],by linarith [hl.1,hr'.1]⟩
    simp only [density, prod_insert (show p ∉ ({r} : Factors) by simp [hpr]), prod_singleton] at hh
    rw [ite_eq_right hpr, ite_eq_right hpr, add_zero, mul_left_comm (g p * g r), ← mul_sub, abs_mul,
      abs_of_nonneg hφ₀, ← mul_assoc (g p)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hφ₁).trans hh

theorem Law.dual_moment_limit (h : Law μ) (hB : 2 ≤ B) (hδ : 0 < δ)
    (u : ℝ) (P : ℝ → Factors) (φ : ℝ → ℕ → ℝ)
    (hs : ∀ z : ℝ, 1 < z → P z ⊆ primes z)
    (hl : ∀ z : ℝ, 1 < z → ∀ p ∈ P z, z^δ ≤ (p:ℝ))
    (hφ : ∀ z : ℝ, 1 < z → ∀ p ∈ P z, 0 ≤ φ z p ∧ φ z p ≤ 1)
    {G H J K : ℝ}
    (hg : Tendsto (fun d : Input B => ∑ p ∈ P d.z, d.g p) (Input.large B) (𝓝 G))
    (hh : Tendsto (fun d : Input B => onePrimeSum μ d.z u d.g (P d.z) (φ d.z) 1)
      (Input.large B) (𝓝 H))
    (hj : Tendsto (fun d : Input B => onePrimeSum μ d.z u d.g (P d.z) (φ d.z) 2)
      (Input.large B) (𝓝 J))
    (hk : Tendsto (fun d : Input B => pairPrimeSum μ d.z u d.g (P d.z) (φ d.z))
      (Input.large B) (𝓝 K)) :
    Tendsto (fun d : Input B => dualMoment d.z u d.g (P d.z) (φ d.z) 1)
      (Input.large B) (𝓝 H) ∧
    Tendsto (fun d : Input B => dualMoment d.z u d.g (P d.z) (φ d.z) 2)
      (Input.large B) (𝓝 (J+K)) := by
  let S := fun d : Input B => ∑ p ∈ P d.z, d.g p
  let M := fun d : Input B => S d * (2*A+1) + S d ^ 2 * (2*A+1) + S d * A
  let m := G * (2*A+1) + G ^ 2 * (2*A+1) + G * A
  have ht : Tendsto M (Input.large B) (𝓝 m) :=
    ((hg.mul_const _).add ((hg.pow 2).mul_const _)).add (hg.mul_const _)
  have he (ε : ℝ) (hε : 0 < ε) : ∀ᶠ d in Input.large B,
      |dualMoment d.z u d.g (P d.z) (φ d.z) 1 -
        onePrimeSum μ d.z u d.g (P d.z) (φ d.z) 1| < ε ∧
      |dualMoment d.z u d.g (P d.z) (φ d.z) 2 -
        (onePrimeSum μ d.z u d.g (P d.z) (φ d.z) 2 +
         pairPrimeSum μ d.z u d.g (P d.z) (φ d.z))| < ε := by
    obtain ⟨e,he,hle⟩ := exists_pos_mul_lt hε (m+1)
    filter_upwards [ht.eventually (gt_mem_nhds (lt_add_one m)),
      Input.tendsto_z.eventually (eventually_gt_atTop 1),
      h.q_uniform hB (u-4) u he, prime_small hB hδ he] with d hd hz hq hsmall
    have hsm (p : ℕ) (hp : p ∈ P d.z) := hsmall p (hs d.z hz hp) (hl d.z hz p hp)
    have h₁ := single_err hB d.hg hz (hs d.z hz) he hsm hq (hφ d.z hz) 1
    have h₂ := single_err hB d.hg hz (hs d.z hz) he hsm hq (hφ d.z hz) 2
    have h₃ := pair_err hB d.hg hz (hs d.z hz) he hsm hq (hφ d.z hz) h
    have hme : M d * e < ε := (mul_lt_mul_of_pos_right hd he).trans (by nlinarith only [hle])
    have hs0 : 0 ≤ S d := sum_nonneg fun p hp => (d.hg.1 p (hs d.z hz hp)).1
    have hA := A_pos
    have hp : 0 ≤ (S d)^2 * ((2*A+1)*e) + S d * (A*e) := by positivity
    unfold M S at hme
    unfold S at hp
    rw [dualMoment_one,dualMoment_two,add_sub_add_comm]
    simp only [pow_one] at h₁
    exact ⟨by linarith only [h₁,hp,hme], (abs_add_le _ _).trans_lt
      (by linarith only [h₂,h₃,hme])⟩
  constructor
  · have hlim : Tendsto (fun d : Input B => dualMoment d.z u d.g (P d.z) (φ d.z) 1 -
        onePrimeSum μ d.z u d.g (P d.z) (φ d.z) 1) (Input.large B) (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      filter_upwards [he ε hε] with d hd
      rw [Real.dist_eq, sub_zero]
      exact hd.1
    simpa using hlim.add hh
  · have hlim : Tendsto (fun d : Input B => dualMoment d.z u d.g (P d.z) (φ d.z) 2 -
        (onePrimeSum μ d.z u d.g (P d.z) (φ d.z) 2 +
         pairPrimeSum μ d.z u d.g (P d.z) (φ d.z))) (Input.large B) (𝓝 0) := by
      refine Metric.tendsto_nhds.mpr fun ε hε => ?_
      filter_upwards [he ε hε] with d hd
      rw [Real.dist_eq, sub_zero]
      exact hd.2
    simpa using hlim.add (hj.add hk)

end
end TwoSieve
