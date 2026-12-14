import CoeffBound
import SingleHits
import Mathlib.Algebra.BigOperators.Field

namespace TwoSieve
open Finset

variable {Ω : Type*}

theorem selberg_moment (s : Finset Ω) (w : Ω → ℝ) (hits : Ω → Factors)
    (I D : Finset Factors) (g : ℕ → ℝ) (a : Factors → ℝ) (X M : ℝ)
    (hd : Downward I) (h0 : ∅ ∈ I) (hg : ∀ d ∈ I, ∀ p ∈ d, 0 ≤ g p ∧ g p < 1)
    (ha : ∀ d ∈ I, |a d| ≤ M) (hy : ∀ x ∈ I, ∀ y ∈ I, x ∪ y ∈ D) :
    |(∑ x ∈ s, w x * indicatorSum I (coeff I g a) (hits x) ^ 2) -
      X * ((∑ d ∈ I, a d ^ 2 * density (odds g) d) / normalizer I g ^ 2)| ≤
      M ^ 2 * remainder D (fun d => intersectionMass s w hits d - X * density g d) := by
  have hm := square_estimate s w hits I D (coeff I g a) (density g) X M
    (coeff_bound I g a M hd h0 hg ha) hy
  rw [← rowSum_square I g a hd (fun d h p hp => (hg d h p hp).2)]
  simp_rw [Finset.sum_div]
  convert hm using 4
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  change _ = rowSum I g a x / normalizer I g * (rowSum I g a y / normalizer I g) * _
  ring

theorem selberg_normalized (I : Finset Factors) (g : ℕ → ℝ) (a : Factors → ℝ)
    (h0 : ∅ ∈ I) (hg : ∀ d ∈ I, ∀ p ∈ d, 0 ≤ g p ∧ g p < 1)
    (ha : ∑ d ∈ I, a d * density (odds g) d = normalizer I g) :
    indicatorSum I (coeff I g a) ∅ = 1 := by
  have hn := zero_lt_one.trans_le (normalizer_ge_one I g h0 hg)
  unfold indicatorSum
  rw [sum_eq_single_of_mem ∅ h0]
  · simp only [coeff, empty_subset, ite_true, row, prod_empty,
      sdiff_empty, one_mul]
    exact (congrArg (· / normalizer I g) ha).trans (div_self hn.ne')
  · intro b _ ne
    simp [ne]

theorem selberg_upper (s : Finset Ω) (w : Ω → ℝ) (hits : Ω → Factors)
    (hw : ∀ x ∈ s, 0 ≤ w x) (I D : Finset Factors) (g : ℕ → ℝ) (X : ℝ)
    (hd : Downward I) (h0 : ∅ ∈ I) (hg : ∀ d ∈ I, ∀ p ∈ d, 0 ≤ g p ∧ g p < 1)
    (hy : ∀ x ∈ I, ∀ y ∈ I, x ∪ y ∈ D) :
    mass s w hits ∅ ≤ X / normalizer I g +
      remainder D (fun d => intersectionMass s w hits d - X * density g d) := by
  have hn := zero_lt_one.trans_le (normalizer_ge_one I g h0 hg)
  have hG := selberg_normalized I g (fun _ => 1) h0 hg (by simp [normalizer])
  have h := charge_singletons s w hits hw ∅ _ hG
  rw [sum_empty, add_zero] at h
  have hM := (abs_le.mp (selberg_moment s w hits I D g (fun _ => 1) X 1 hd h0 hg
    (by simp) hy)).2
  simp only [one_pow, one_mul] at hM
  have eq : X * ((∑ d ∈ I, density (odds g) d) / normalizer I g ^ 2) = X / normalizer I g := by
    change X * (normalizer I g / normalizer I g ^ 2) = _
    field_simp
  rw [eq] at hM
  exact h.trans (by linarith)

end TwoSieve
