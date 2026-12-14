import Level

namespace TwoSieve
open Finset
noncomputable section

def dualM (P : Factors) (φ : ℕ → ℝ) (e : Factors) :=
  ∑ p ∈ P, if p ∈ e then φ p else 0

def dualMoment (z u : ℝ) (g : ℕ → ℝ) (P : Factors) (φ : ℕ → ℝ) (n : ℕ) :=
  A * V (primes z) g * (∑ e ∈ moduli (primes z) (z ^ (u/2)),
    dualM P φ e ^ n * density (odds g) e)

end
end TwoSieve
