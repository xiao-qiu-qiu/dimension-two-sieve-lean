import FiniteSelberg

namespace TwoSieve
open Finset

private theorem row_singleton (g : ℕ → ℝ) (d : Factors) (p : ℕ) (hp : 0 < g p) (h : p ∈ d) :
    row g d {p} = -(density (odds g) d / g p) := by
  rw [row, prod_singleton, sdiff_singleton_eq_erase, density, ← mul_prod_erase d (odds g) h]
  unfold odds
  field_simp

theorem selberg_singleton (I : Finset Factors) (g : ℕ → ℝ) (a : Factors → ℝ) (p : ℕ)
    (hd : Downward I) (h0 : ∅ ∈ I) (hg : ∀ d ∈ I, ∀ r ∈ d, 0 ≤ g r ∧ g r < 1)
    (hp : 0 < g p) (ha : ∑ d ∈ I, a d * density (odds g) d = normalizer I g) :
    indicatorSum I (coeff I g a) {p} =
      1 - (∑ d ∈ I with p ∈ d, a d * density (odds g) d) / (g p * normalizer I g) := by
  have hdiff : indicatorSum I (coeff I g a) {p} - indicatorSum I (coeff I g a) ∅ =
      coeff I g a {p} := by
    unfold indicatorSum
    rw [← sum_sub_distrib, sum_eq_single {p}]
    · simp
    · intro d _ hne
      simp [subset_singleton_iff, hne]
    · intro hne
      have hs (d : Factors) (hi : d ∈ I) : ¬({p} : Factors) ⊆ d := fun h => hne (hd d hi _ h)
      unfold coeff
      rw [sum_eq_zero (fun d hi => ite_eq_right (hs d hi)), zero_div]
      simp
  rw [selberg_normalized I g a h0 hg ha] at hdiff
  rw [sub_eq_iff_eq_add.mp hdiff, add_comm, sub_eq_add_neg]
  congr 1
  unfold coeff
  simp only [singleton_subset_iff, ← sum_filter]
  rw [div_mul_eq_div_div, ← neg_div]
  congr 1
  rw [sum_div, ← sum_neg_distrib]
  refine sum_congr rfl fun d hi => ?_
  rw [row_singleton g d p hp (mem_filter.mp hi).2]
  ring

theorem selberg_centered_moments (I : Finset Factors) (g : ℕ → ℝ) (M : Factors → ℝ) (Q Em : ℝ)
    (h0 : ∅ ∈ I) (hg : ∀ d ∈ I, ∀ p ∈ d, 0 ≤ g p ∧ g p < 1)
    (hEm : Em = (∑ d ∈ I, M d * density (odds g) d) / normalizer I g) :
    (∑ d ∈ I, (1 - Q * (M d - Em)) * density (odds g) d) = normalizer I g ∧
    (∑ d ∈ I, (1 - Q * (M d - Em))^2 * density (odds g) d) / normalizer I g ^ 2 =
      (1 + Q^2 * ((∑ d ∈ I, M d ^ 2 * density (odds g) d) / normalizer I g - Em^2)) /
        normalizer I g := by
  have hn := zero_lt_one.trans_le (normalizer_ge_one I g h0 hg)
  have hm := (eq_div_iff hn.ne').mp hEm
  have hlin : (∑ d ∈ I, (M d - Em) * density (odds g) d) = 0 := by
    simp_rw [sub_mul, sum_sub_distrib, ← mul_sum]
    exact sub_eq_zero.mpr hm.symm
  have hs : (∑ d ∈ I, (M d - Em)^2 * density (odds g) d) =
      (∑ d ∈ I, M d^2 * density (odds g) d) - Em^2 * normalizer I g := by
    calc
      _ = ∑ d ∈ I, (M d^2 * density (odds g) d - Em^2 * density (odds g) d -
          2*Em * ((M d - Em) * density (odds g) d)) := sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hlin, mul_zero, sub_zero]; rfl
  constructor
  · simp_rw [sub_mul, one_mul, mul_assoc Q, sum_sub_distrib, ← mul_sum, hlin, mul_zero, sub_zero]
    rfl
  · have he : (∑ d ∈ I, (1 - Q * (M d - Em))^2 * density (odds g) d) =
        normalizer I g + Q^2 * ((∑ d ∈ I, M d^2 * density (odds g) d) - Em^2 * normalizer I g) := by
      calc
        _ = ∑ d ∈ I, (density (odds g) d - 2*Q * ((M d - Em) * density (odds g) d) +
            Q^2 * ((M d - Em)^2 * density (odds g) d)) := sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hlin, hs,
          mul_zero, sub_zero]; rfl
    rw [he]
    field_simp

end TwoSieve
