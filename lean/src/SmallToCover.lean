import Cover
import CRTCount
import Mathlib.Tactic.FieldSimp

/-! A quantitative lower bound after sieving by the small primes implies the
uniform two-class covering bound. -/

open Finset

namespace TwoSieve

/-- Complete systems of forbidden representatives, including primes outside the cover. -/
def FullClasses (bad : ℕ → Finset ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (bad p).card = (if p = 2 then 1 else 2) ∧
    ∀ b ∈ bad p, 0 ≤ b ∧ b < (p : ℤ)

/-- The cutoff is strict also when `z` is a prime. -/
noncomputable def intervalSurvivors (a : ℤ) (m : ℕ) (z : ℝ) (bad : ℕ → Finset ℤ) : Finset ℤ :=
  {n ∈ Ico a (a + m) | ∀ p ∈ (range ⌈z⌉₊).filter Nat.Prime, n % (p : ℤ) ∉ bad p}

def SmallLower : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ (a : ℤ) (bad : ℕ → Finset ℤ),
    FullClasses bad →
    let m := ⌈(k : ℝ) ^ (421 / 100 : ℝ)⌉₊
    let z := (k : ℝ) ^ (1 + 1 / 1000000 : ℝ)
    A * (m : ℝ) / (k : ℝ) ^ (1 / 2000000 : ℝ) ≤ ((intervalSurvivors a m z bad).card : ℝ)

/-- Reducing representatives and filling vacant slots can only enlarge a cover. -/
theorem extend_classes (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (bad : ℕ → Finset ℤ)
    (hb : ∀ p ∈ P, (bad p).card ≤ if p = 2 then 1 else 2) :
    ∃ full, FullClasses full ∧ ∀ p ∈ P, ∀ b ∈ bad p, b % (p : ℤ) ∈ full p := by
  let reps (p : ℕ) := if p ∈ P then (bad p).image (· % (p : ℤ)) else ∅
  have h (p : ℕ) : ∃ t : Finset ℤ, p.Prime → reps p ⊆ t ∧ t ⊆ Ico 0 (p : ℤ) ∧
      t.card = (if p = 2 then 1 else 2) := by
    by_cases hprime : p.Prime
    · have hpos := Int.natCast_pos.mpr hprime.pos
      have hsub : reps p ⊆ Ico 0 (p : ℤ) := by
        intro x hx
        unfold reps at hx
        split at hx
        · obtain ⟨v, _, rfl⟩ := mem_image.mp hx
          exact mem_Ico.mpr ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩
        · simp at hx
      have hc : (reps p).card ≤ if p = 2 then 1 else 2 := by
        unfold reps
        split
        · exact card_image_le.trans (hb _ ‹_›)
        · simp
      have hm : (if p = 2 then 1 else 2) ≤ (Ico 0 (p : ℤ)).card := by
        rw [Int.card_Ico, sub_zero, Int.toNat_natCast]
        exact le_trans (by split <;> decide) hprime.two_le
      obtain ⟨t, ht⟩ := exists_subsuperset_card_eq hsub hc hm
      exact ⟨t, fun _ => ht⟩
    · exact ⟨∅, fun hh => (hprime hh).elim⟩
  choose full hfull using h
  refine ⟨full, fun p hprime => ⟨(hfull p hprime).2.2, fun _ ha =>
    mem_Ico.mp ((hfull p hprime).2.1 ha)⟩, ?_⟩
  intro p hmem b hb'
  apply (hfull p (hp p hmem)).1
  rw [show reps p = _ from ite_eq_left hmem]
  exact mem_image_of_mem _ hb'

private theorem single_large_prime (a : ℤ) (m p : ℕ) (hp : p.Prime)
    (z : ℝ) (hz : 0 < z) (hzm : z ≤ m) (hzp : z ≤ p) (bad : ℕ → Finset ℤ)
    (hb : FullClasses bad) :
    (#{n ∈ Ico a (a + m) | n % (p : ℤ) ∈ bad p} : ℝ) ≤ 4 * m / z := by
  have hcard : (bad p).card ≤ 2 := by rw [(hb p hp).1]; split <;> decide
  have hc := crt_count a m {p} (by simpa) bad (by simpa using (hb p hp).2)
    (by simpa using hcard)
  simp only [mem_singleton, forall_eq, prod_singleton, card_singleton, pow_one, abs_le] at hc
  have hfrac : ((bad p).card : ℝ) / p ≤ 2 / z :=
    div_le_div₀ (by norm_num) (by exact_mod_cast hcard) hz hzp
  have htwo : (2 : ℝ) ≤ 2 * m / z := (le_div_iff₀ hz).mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg (α := ℝ) m)
  calc
    _ ≤ 2 + m * (((bad p).card : ℝ) / p) := sub_le_iff_le_add.mp hc.2
    _ ≤ 2 * m / z + m * (2 / z) := add_le_add htwo hmul
    _ = _ := by ring

/-- Under a complete cover, each small-prime survivor lies in a class at a large prime. -/
theorem large_prime_loss (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (k : ℕ) (hk : P.card ≤ k)
    (a : ℤ) (m : ℕ) (z : ℝ) (hz : 0 < z) (hzm : z ≤ m) (bad : ℕ → Finset ℤ)
    (hb : FullClasses bad)
    (hcov : ∀ n : ℤ, a ≤ n → n < a + m → ∃ p ∈ P, n % (p : ℤ) ∈ bad p) :
    ((intervalSurvivors a m z bad).card : ℝ) ≤ k * (4 * m / z) := by
  let Q := P.filter fun p : ℕ => z ≤ (p : ℝ)
  let hits := fun p : ℕ => {n ∈ Ico a (a + m) | n % (p : ℤ) ∈ bad p}
  have hsub : intervalSurvivors a m z bad ⊆ Q.biUnion hits := by
    intro n hn
    obtain ⟨hi, hav⟩ := mem_filter.mp hn
    obtain ⟨p, hP, hb'⟩ := hcov n (mem_Ico.mp hi).1 (mem_Ico.mp hi).2
    have hz' : z ≤ p := by
      by_contra! hlt
      exact hav p (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hlt), hp p hP⟩) hb'
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hP, hz'⟩, mem_filter.mpr ⟨hi, hb'⟩⟩
  calc
    _ ≤ (↑(∑ p ∈ Q, (hits p).card) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)
    _ ≤ ∑ _p ∈ Q, (4 : ℝ) * m / z := by
      rw [Nat.cast_sum]
      refine sum_le_sum fun p hq => ?_
      obtain ⟨hP, hz'⟩ := mem_filter.mp hq
      exact single_large_prime a m p (hp p hP) z hz hzm hz' bad hb
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        ((card_le_card (filter_subset _ _)).trans hk)) (by positivity)

private theorem loss_strict (A x M : ℝ) (hA : 0 < A) (hx : 0 < x) (hM : 0 < M)
    (hlarge : (5 / A) ^ (1 / 2000000 : ℝ)⁻¹ ≤ x) :
    x * (4 * M / x ^ (1 + 1 / 1000000 : ℝ)) < A * M / x ^ (1 / 2000000 : ℝ) := by
  let t := x ^ (1 / 2000000 : ℝ)
  have ht : 0 < t := by unfold t; positivity
  have hlt : 4 < A * t := by
    have hpow := Real.rpow_le_rpow (by positivity) hlarge
      (show (0 : ℝ) ≤ 1 / 2000000 by norm_num)
    rw [Real.rpow_inv_rpow (by positivity) (by norm_num)] at hpow
    have h5 : 5 ≤ t * A := (div_le_iff₀ hA).mp hpow
    linarith
  have hz : x ^ (1 + 1 / 1000000 : ℝ) = x * (t * t) := by
    rw [show (1 + 1 / 1000000 : ℝ) = 1 + (1 / 2000000 + 1 / 2000000) by norm_num,
      Real.rpow_add hx, Real.rpow_one, Real.rpow_add hx]
  rw [hz]
  change x * (4 * M / (x * (t * t))) < A * M / t
  field_simp
  linarith only [hlt]

/-- A complete cover for any `k ≥ 1` can be tested at the larger parameter
`max k R`, where `R` is a fixed threshold for both the sieve and the loss. -/
theorem cover_of_smallLower (hs : SmallLower) : ∃ C : ℝ, CoverBound C := by
  obtain ⟨A, hA, K, hsmall⟩ := hs
  let R := max K ⌈(5 / A) ^ (1 / 2000000 : ℝ)⁻¹⌉₊
  refine ⟨((R : ℝ) + 1) ^ (421 / 100 : ℝ), ?_⟩
  intro k hk P hp hP bad hb a m hcov
  obtain ⟨full, hfull, hsub⟩ := extend_classes P hp bad hb
  let j := max k R
  have hkj : k ≤ j := le_max_left _ _
  have hRj : R ≤ j := le_max_right _ _
  have hKj : K ≤ j := (le_max_left _ _).trans hRj
  have hj : (1 : ℝ) ≤ j := by exact_mod_cast hk.trans hkj
  have hjpos := zero_lt_one.trans_le hj
  let M := ⌈(j : ℝ) ^ (421 / 100 : ℝ)⌉₊
  let z := (j : ℝ) ^ (1 + 1 / 1000000 : ℝ)
  have hz : 0 < z := by unfold z; positivity
  have hzm : z ≤ M := (Real.rpow_le_rpow_of_exponent_le hj
    (show (1 + 1 / 1000000 : ℝ) ≤ 421 / 100 by norm_num)).trans (Nat.le_ceil _)
  have hm : m < M := by
    by_contra! hle
    have hcovered : ∀ n : ℤ, a ≤ n → n < a + M → ∃ p ∈ P, n % (p : ℤ) ∈ full p := by
      intro n hlo hhi
      obtain ⟨p, hmem, b, hb', heq⟩ := hcov n hlo (by omega)
      exact ⟨p, hmem, heq.eq.symm ▸ hsub p hmem b hb'⟩
    have hupper := large_prime_loss P hp j (hP.trans hkj) a M z hz hzm full hfull hcovered
    have hlarge : (5 / A) ^ (1 / 2000000 : ℝ)⁻¹ ≤ j :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hRj))
    exact (loss_strict A j M hA hjpos (hz.trans_le hzm) hlarge).not_ge
      ((hsmall j hKj a full hfull).trans hupper)
  have hjk : (j : ℝ) ≤ ((R : ℝ) + 1) * k := by
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [show j = max k R from rfl, Nat.cast_max, add_mul, one_mul]
    exact max_le (le_add_of_nonneg_left (by positivity))
      ((le_mul_of_one_le_right (Nat.cast_nonneg _) hk').trans
        (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  rw [← Real.mul_rpow (by positivity) (by positivity)]
  exact (Nat.lt_ceil.mp hm).le.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hjk (by norm_num))

end TwoSieve
