import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq

/-! Martin's ideal avoidance problem reduces to two forbidden classes per rational
prime, with at most one class at 2. The argument works for every quadratic field. -/

open NumberField Ideal

namespace TwoSieve.Martin

variable {K : Type*} [Field K] [NumberField K]

/-- Martin's restriction at 2. A split prime over 2 is one of two distinct
prime ideals whose product is `(2)`. -/
def Admissible (a : Ideal (𝓞 K)) (α : 𝓞 K) : Prop :=
  Ideal.span {(2 : 𝓞 K)} ∣ a →
    ¬ ∃ P Q : Ideal (𝓞 K), P.IsPrime ∧ Q.IsPrime ∧ P ≠ Q ∧
      Ideal.span {(2 : 𝓞 K)} = P * Q ∧ Ideal.span {(2 : 𝓞 K), α} = P

omit [NumberField K] in
private lemma mem_prime {P : Ideal (𝓞 K)} {p : ℕ}
    (hp : (P.under ℤ).absNorm = p) : (p : 𝓞 K) ∈ P := by
  rw [← hp]
  exact Int.absNorm_under_mem P

/-- Two different maximal ideals over `p` already exhaust the norm of `(p)`. -/
private lemma split_of_ne (hK : Module.finrank ℚ K = 2) {p : ℕ} (hp : p.Prime)
    {P Q : Ideal (𝓞 K)} (hP : P.IsMaximal) (hQ : Q.IsMaximal)
    (hpP : (P.under ℤ).absNorm = p) (hpQ : (Q.under ℤ).absNorm = p) (hne : P ≠ Q) :
    Ideal.span {(p : 𝓞 K)} = P * Q := by
  have hle : Ideal.span {(p : 𝓞 K)} ≤ P * Q := by
    rw [Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr
      (hP.coprime_of_ne hQ hne)), Ideal.span_singleton_le_iff_mem]
    exact ⟨mem_prime hpP, mem_prime hpQ⟩
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.mpr hle
  have hnorm := congrArg Ideal.absNorm hI
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, hK, map_mul, map_mul, pow_two] at hnorm
  have hdiv : p * p ∣ P.absNorm * Q.absNorm := by
    exact mul_dvd_mul (hpP ▸ Int.absNorm_under_dvd_absNorm P)
      (hpQ ▸ Int.absNorm_under_dvd_absNorm Q)
  have heq := Nat.dvd_antisymm hdiv (show P.absNorm * Q.absNorm ∣ p * p from ⟨_, hnorm⟩)
  rw [← heq] at hnorm
  have hone : I.absNorm = 1 := mul_left_cancel₀ (mul_ne_zero hp.ne_zero hp.ne_zero)
    (hnorm.symm.trans (mul_one _).symm)
  rw [hI, Ideal.absNorm_eq_one_iff.mp hone, Ideal.mul_top]

private structure Hit (a : Ideal (𝓞 K)) (α : 𝓞 K) (p : ℕ) (b : ℤ) (P : Ideal (𝓞 K)) : Prop where
  maximal : P.IsMaximal
  over : (P.under ℤ).absNorm = p
  contains : a ≤ P
  zero_le : 0 ≤ b
  lt : b < p
  mem : α + (b : 𝓞 K) ∈ P

variable {a : Ideal (𝓞 K)} {α : 𝓞 K} {p : ℕ} {x y : ℤ} {P Q : Ideal (𝓞 K)}

omit [NumberField K] in
private lemma Hit.distinct (hx : Hit a α p x P) (hy : Hit a α p y Q) (hne : x ≠ y) : P ≠ Q := by
  rintro rfl
  have hm : ((y - x : ℤ) : 𝓞 K) ∈ P := by
    simpa only [Int.cast_sub, add_sub_add_left_eq_sub] using P.sub_mem hy.mem hx.mem
  rw [Int.cast_mem_ideal_iff, hx.over, ← Int.modEq_iff_dvd, Int.ModEq,
    Int.emod_eq_of_lt hx.zero_le hx.lt, Int.emod_eq_of_lt hy.zero_le hy.lt] at hm
  exact hne hm

private lemma no_two_parities (hK : Module.finrank ℚ K = 2) (hα : Admissible a α)
    (hx : Hit a α 2 0 P) (hy : Hit a α 2 1 Q) : False := by
  have hne := hx.distinct hy zero_ne_one
  have hs : Ideal.span {(2 : 𝓞 K)} = P * Q := by
    simpa using split_of_ne hK Nat.prime_two hx.maximal hy.maximal hx.over hy.over hne
  have hd : Ideal.span {(2 : 𝓞 K)} ∣ a := by
    rw [hs, Ideal.dvd_iff_le, Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr
      (hx.maximal.coprime_of_ne hy.maximal hne))]
    exact le_inf hx.contains hy.contains
  apply hα hd
  refine ⟨P, Q, hx.maximal.isPrime, hy.maximal.isPrime, hne, hs, ?_⟩
  have hmem : α ∈ P := by simpa using hx.mem
  have hmem' : α + 1 ∈ Q := by simpa using hy.mem
  rw [Ideal.span_insert, hs]
  refine le_antisymm (sup_le Ideal.mul_le_left ((Ideal.span_singleton_le_iff_mem _).mpr hmem)) ?_
  intro z hz
  have h₁ : z * (α + 1) ∈ P * Q := Ideal.mul_mem_mul hz hmem'
  have h₂ : z * α ∈ Ideal.span {α} := Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  simpa only [mul_add, mul_one, add_sub_cancel_left] using
    (P * Q ⊔ Ideal.span {α}).sub_mem (Ideal.mem_sup_left h₁) (Ideal.mem_sup_right h₂)

private lemma card_bound (hK : Module.finrank ℚ K = 2) (hα : Admissible a α) (hp : p.Prime)
    (s : Finset ℤ) (hs : ∀ b ∈ s, ∃ M, Hit a α p b M) :
    s.card ≤ if p = 2 then 1 else 2 := by
  split
  · subst p
    rw [Finset.card_le_one]
    intro b hb c hc
    obtain ⟨M, hM⟩ := hs b hb
    obtain ⟨N, hN⟩ := hs c hc
    have := hM.zero_le
    have := hM.lt
    have := hN.zero_le
    have := hN.lt
    by_contra hne
    have hcases : (b = 0 ∧ c = 1) ∨ (b = 1 ∧ c = 0) := by omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact no_two_parities hK hα hM hN
    · exact no_two_parities hK hα hN hM
  · by_contra! hcard
    obtain ⟨b, c, d, hb, hc, hd, hbc, hbd, hcd⟩ := Finset.two_lt_card_iff.mp hcard
    obtain ⟨M, hM⟩ := hs b hb
    obtain ⟨N, hN⟩ := hs c hc
    obtain ⟨L, hL⟩ := hs d hd
    have hle : M * N ≤ L := by
      rw [← split_of_ne hK hp hM.maximal hN.maximal hM.over hN.over (hM.distinct hN hbc),
        Ideal.span_singleton_le_iff_mem]
      exact mem_prime hL.over
    rcases hL.maximal.isPrime.mul_le.mp hle with h | h
    · exact hM.distinct hL hbd (hM.maximal.eq_of_le hL.maximal.ne_top h)
    · exact hN.distinct hL hcd (hN.maximal.eq_of_le hL.maximal.ne_top h)

/-- Avoiding the forbidden residue classes ensures coprimality with `a`. -/
theorem exists_bad (hK : Module.finrank ℚ K = 2) (a : Ideal (𝓞 K)) (ha : a ≠ ⊥)
    (α : 𝓞 K) (hα : Admissible a α) :
    ∃ bad : ℕ → Finset ℤ,
      (∀ p ∈ a.absNorm.primeFactors, (bad p).card ≤ if p = 2 then 1 else 2) ∧
      ∀ n : ℤ, (∀ p ∈ a.absNorm.primeFactors, ∀ b ∈ bad p, ¬ (n ≡ b [ZMOD (p : ℤ)])) →
        a ⊔ Ideal.span {α + (n : 𝓞 K)} = ⊤ := by
  classical
  let bad := fun p : ℕ => (Finset.Ico (0 : ℤ) (p : ℤ)).filter (fun b => ∃ M, Hit a α p b M)
  refine ⟨bad, fun p hp => card_bound hK hα (Nat.mem_primeFactors.mp hp).1 _
    (fun _ hb => (Finset.mem_filter.mp hb).2), ?_⟩
  intro n hn
  by_contra hnt
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hnt
  rw [sup_le_iff, Ideal.span_singleton_le_iff_mem] at hle
  let p := (M.under ℤ).absNorm
  have : NeZero M := ⟨Ideal.IsMaximal.ne_bot_of_isIntegral_int M⟩
  have hp : p.Prime := Nat.absNorm_under_prime M
  have hd : p ∣ a.absNorm := (Int.absNorm_under_dvd_absNorm M).trans
    (Ideal.absNorm_dvd_absNorm_of_le hle.1)
  have hp' : p ∈ a.absNorm.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hp, hd, Ideal.absNorm_eq_zero_iff.not.mpr ha⟩
  let b := n % (p : ℤ)
  have hpos : (0 : ℤ) < p := Int.natCast_pos.mpr hp.pos
  have hb : 0 ≤ b := Int.emod_nonneg _ hpos.ne'
  have hlt : b < p := Int.emod_lt_of_pos _ hpos
  have hmod : n ≡ b [ZMOD (p : ℤ)] := (Int.emod_emod _ _).symm
  apply hn p hp' b _ hmod
  refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hb, hlt⟩, M, hM, rfl, hle.1, hb, hlt, ?_⟩
  have hsub : ((b - n : ℤ) : 𝓞 K) ∈ M := Int.cast_mem_ideal_iff.mpr hmod.dvd
  rw [Int.cast_sub] at hsub
  simpa only [add_assoc, add_sub_cancel] using M.add_mem hle.2 hsub

end TwoSieve.Martin
