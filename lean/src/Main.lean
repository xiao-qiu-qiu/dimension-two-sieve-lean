import Applications
import GridChain
import GridTable

/-! Dimension two at level 4.210, and the two covering bounds. -/

namespace TwoSieve
open NumberField

/-- Uniform epsilon form of the lower sieve. For each fixed local density bound
and error tolerance, the same `Z` and `η` work for every finite sample. -/
theorem lower_sieve_4210 :
    ∀ B : ℝ, 2 ≤ B → ∀ ε : ℝ, 0 < ε → ∃ Z η : ℝ, 0 < η ∧
    ∀ z : ℝ, Z ≤ z → ∀ g : ℕ → ℝ, Balanced B z g →
    ∀ (Ω : Type) (s : Finset Ω) (w : Ω → ℝ) (hits : Ω → Factors) (X : ℝ),
    (∀ x ∈ s, 0 ≤ w x) → 0 < X →
    remainder (moduli (primes z) (z ^ (421/100 : ℝ)))
      (fun d => intersectionMass s w hits d - X * density g d) ≤
        η * (X * V (primes z) g) →
    (1/50000 - ε) * A * X * V (primes z) g ≤ survivors s w hits (primes z) := by
  obtain ⟨μ,hμ⟩ := law_exists
  have hq : Grid.QBounds μ := by
    refine ⟨hμ, ?_, ?_⟩
    · intro j hj
      rw [mul_comm]
      exact (Grid.qTable_spec hμ hj).1
    · intro j hj
      rw [mul_comm]
      exact (Grid.qTable_spec hμ hj).2
  exact lower_sieve_of_le (Grid.table_bound hq)

/-- An absolute bound for completely covered intervals of consecutive integers. -/
theorem two_class_cover_4210 :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → P.card ≤ k →
    ∀ bad : ℕ → Finset ℤ, (∀ p ∈ P, (bad p).card ≤ if p = 2 then 1 else 2) →
    ∀ (a : ℤ) (m : ℕ),
      (∀ n : ℤ, a ≤ n → n < a + m → ∃ p ∈ P, ∃ b ∈ bad p, n ≡ b [ZMOD (p : ℤ)]) →
      (m : ℝ) ≤ C * (k : ℝ) ^ (421/100 : ℝ) :=
  cover_of_main lower_sieve_4210

/-- Martin's closed-interval property, uniformly for all quadratic fields.
The prime count is that of the absolute ideal norm in ℕ. -/
theorem martin_4210 :
    ∃ D : ℝ, ∀ {K : Type*} [Field K] [NumberField K], Module.finrank ℚ K = 2 →
    ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ α : 𝓞 K, Martin.Admissible a α →
    ∀ x y : ℝ, D * (1 + (a.absNorm.primeFactors.card : ℝ)) ^ (421/100 : ℝ) ≤ y - x →
      ∃ n : ℤ, x ≤ n ∧ (n : ℝ) ≤ y ∧ a ⊔ Ideal.span {α + (n : 𝓞 K)} = ⊤ :=
  martin_of_main lower_sieve_4210

end TwoSieve
