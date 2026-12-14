import LimitLawCompact
import Laplace
import MertensTwo

/-! Existence of the dimension-two concentration law via the prime Bernoulli model. -/

open Real Finset Filter MeasureTheory
open scoped Topology

namespace DimensionTwoSieve

/-- A probability law with every real exponential moment, realized from the local
weights `1/2` at 2 and `2/p` at odd primes by compactness. -/
theorem exists_dimension_two_law :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, 0 ≤ x) ∧
      ∀ t : ℝ, Integrable (fun x => exp (-t*x)) μ ∧
        (∫ x, exp (-t*x) ∂μ) = exp (2 * ∫ y in (0 : ℝ)..2, (exp (-t*y) - 1) / y) := by
  let w := fun i : ℝ => max 2 i
  let P := fun i => (range ⌈w i⌉₊).filter Nat.Prime
  let g := fun p : ℕ => if p = 2 then (1 : ℝ)/2 else 2/p
  let y := fun i (p : ℕ) => 2 * log p / log (w i)
  let Y := fun i (d : Finset ℕ) => ∑ p ∈ d, y i p
  let a := fun i (d : Finset ℕ) => (∏ p ∈ P i, (1-g p)) * ∏ p ∈ d, g p / (1-g p)
  have hp (i : ℝ) (p : ℕ) (h : p ∈ P i) :
      (2 : ℝ) ≤ p ∧ (p : ℝ) < w i ∧ 0 ≤ g p ∧ g p ≤ 3 / p ∧ g p < 1 := by
    obtain ⟨hmem, hprime⟩ := mem_filter.mp h
    obtain ⟨hg, hgb⟩ := two_density_bounds hprime
    refine ⟨by exact_mod_cast hprime.two_le, Nat.lt_ceil.mp (mem_range.mp hmem), hg,
      (le_min_iff.mp hgb).1, ?_⟩
    exact lt_of_le_of_lt (le_min_iff.mp hgb).2 (by norm_num)
  have hprod (i t : ℝ) : (∏ p ∈ P i, (1 - g p + g p * exp (-t * y i p))) =
      ∑ d ∈ (P i).powerset, a i d * exp (-t * Y i d) :=
    bernoulli_laplace_eq (P i) g (y i) (fun p h => (hp i p h).2.2.2.2) t
  have ha (i : ℝ) (d : Finset ℕ) (hd : d ∈ (P i).powerset) : 0 ≤ a i d ∧ 0 ≤ Y i d := by
    have hs := mem_powerset.mp hd
    constructor
    · refine mul_nonneg (prod_nonneg fun p h => sub_nonneg.mpr (hp i p h).2.2.2.2.le)
        (prod_nonneg fun p h => ?_)
      exact div_nonneg (hp i p (hs h)).2.2.1 (sub_nonneg.mpr (hp i p (hs h)).2.2.2.2.le)
    · refine sum_nonneg fun p h => div_nonneg (mul_nonneg (by norm_num) (log_nonneg ?_))
        (log_nonneg (le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_max_left _ _)))
      exact le_trans (by norm_num : (1 : ℝ) ≤ 2) (hp i p (hs h)).1
  have hs (i : ℝ) : (∑ d ∈ (P i).powerset, a i d) = 1 := by
    simpa using (hprod i 0).symm
  obtain ⟨C, hC⟩ := mertens_two
  have hd (i u : ℝ) (hu : 2 ≤ u) (huw : u ≤ w i) :
      |(∑ p ∈ P i with ((p : ℕ) : ℝ) < u, g p * log p) - 2 * log u| ≤ C := by
    have heq : (P i).filter (fun p : ℕ => (p : ℝ) < u) = (range ⌈u⌉₊).filter Nat.Prime := by
      ext p
      simp only [P, mem_filter, mem_range, Nat.lt_ceil]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans_le huw, h.2⟩, h.1⟩⟩
    rw [heq]
    exact hC u hu
  have hw : Tendsto w atTop atTop := tendsto_atTop_mono (fun _ => le_max_right _ _) tendsto_id
  refine exists_law_of_atomic_laplace (l := atTop) (fun i => (P i).powerset) a Y ha hs
    (fun t => exp (2 * ∫ y in (0 : ℝ)..2, (exp (-t*y) - 1) / y)) (fun t => ?_)
  have ht := bernoulli_laplace_tendsto P (fun _ => g) (B := 3) (C := C) (by norm_num) hw
    (Eventually.of_forall fun i p h => ⟨(hp i p h).1, (hp i p h).2.1,
      (hp i p h).2.2.1, (hp i p h).2.2.2.1⟩) (Eventually.of_forall hd) t
  exact ht.congr' (Eventually.of_forall fun i => hprod i t)

end DimensionTwoSieve
