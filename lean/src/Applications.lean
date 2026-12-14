import ApplySieve
import StrictLevel

namespace TwoSieve
open NumberField

theorem cover_of_main (hs : LowerSieve (421/100) (1/50000)) :
    ∃ C : ℝ, CoverBound C := cover_of_smallLower (small_of_strict (strict_of_main hs))

theorem martin_of_main (hs : LowerSieve (421/100) (1/50000)) :
    ∃ D : ℝ, ∀ {K : Type*} [Field K] [NumberField K], Module.finrank ℚ K = 2 →
      ∀ (a : Ideal (𝓞 K)), a ≠ ⊥ → ∀ α : 𝓞 K, Martin.Admissible a α →
      ∀ x y : ℝ, D * (1 + (a.absNorm.primeFactors.card : ℝ)) ^ (421 / 100 : ℝ) ≤ y - x →
        ∃ n : ℤ, x ≤ n ∧ (n : ℝ) ≤ y ∧ a ⊔ Ideal.span {α + (n : 𝓞 K)} = ⊤ := by
  obtain ⟨C,hc⟩ := cover_of_main hs
  exact ⟨C + 1, fun hK a ha α hα x y => Martin.closed_interval_of_cover hc hK a ha α hα x y⟩

end TwoSieve
