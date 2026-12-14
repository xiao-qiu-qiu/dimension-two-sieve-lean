import Conjectures.Goldbach.Landau1900Selberg1954KPrimeFactorsAsymptotic.Mertens

/-! The dimension-two hypotheses for one forbidden class at 2 and two at odd primes. -/

open Real Finset

namespace DimensionTwoSieve

theorem two_density_bounds {p : ℕ} (hp : p.Prime) :
    0 ≤ (if p = 2 then 1/2 else 2/(p : ℝ)) ∧
    (if p = 2 then 1/2 else 2/(p : ℝ)) ≤ min (3/(p : ℝ)) (1 - 1/3) := by
  by_cases h : p = 2
  · norm_num [h]
  have h₃ : (3 : ℝ) ≤ p := by
    have := hp.two_le
    exact_mod_cast (show 3 ≤ p by omega)
  have hpos : (0 : ℝ) < p := by linarith
  rw [ite_eq_right h]
  refine ⟨by positivity, le_min (by gcongr; norm_num) ?_⟩
  rw [div_le_iff₀ hpos]
  linarith

private theorem sum_weighted (s : Finset ℕ) :
    (∑ p ∈ s, (if p = 2 then 1/2 else 2/(p : ℝ)) * log p) =
    2 * (∑ p ∈ s, log p / p) - (if 2 ∈ s then log 2 / 2 else 0) := by
  have hs (p : ℕ) : (if p = 2 then 1/2 else 2/(p : ℝ)) * log p =
      2 * (log p / p) - (if p = 2 then log 2 / 2 else 0) := by
    by_cases h : p = 2
    · norm_num [h]; ring
    · rw [ite_eq_right h, ite_eq_right h]; ring
  simp_rw [hs]
  rw [sum_sub_distrib, ← mul_sum, sum_ite_eq']

/-- Real cutoffs are strict, including when `w` is itself a prime. -/
theorem mertens_two : ∃ B : ℝ, ∀ w : ℝ, 2 ≤ w →
    |(∑ p ∈ (range ⌈w⌉₊).filter Nat.Prime,
      (if p = 2 then 1/2 else 2/(p : ℝ)) * log p) - 2 * log w| ≤ B := by
  obtain ⟨C, _, hc⟩ := WeightedTorusJets.Mertens.prime_log_div_bounded_error
  refine ⟨2*C + 3*log 2, fun w hw => ?_⟩
  let n := ⌈w⌉₊ - 1
  have hw0 : 0 < w := by linarith
  have heq : (n : ℝ) = (⌈w⌉₊ : ℝ) - 1 := by
    rw [show n = ⌈w⌉₊ - 1 from rfl, Nat.cast_sub (Nat.one_le_ceil_iff.mpr hw0), Nat.cast_one]
  have hn : 1 ≤ (n : ℝ) := by linarith [Nat.le_ceil w]
  have hn0 : 0 < (n : ℝ) := by linarith
  have h₁ : log n ≤ log w := log_le_log hn0 (by linarith [Nat.ceil_lt_add_one hw0.le])
  have h₂ : log w ≤ log 2 + log n := by
    rw [← log_mul (by norm_num) hn0.ne']
    exact log_le_log hw0 (by linarith [Nat.le_ceil w])
  have hb := hc n hn
  rw [Nat.floor_natCast, abs_le] at hb
  have hlog : 0 ≤ log 2 := log_nonneg (by norm_num)
  rw [← Nat.primesBelow_eq_filter_range, Nat.primesBelow_eq_primesLE_sub_one,
    show ⌈w⌉₊ - 1 = n from rfl, sum_weighted, abs_le]
  split_ifs <;> constructor <;> linarith only [hb.1, hb.2, h₁, h₂, hlog]

end DimensionTwoSieve
