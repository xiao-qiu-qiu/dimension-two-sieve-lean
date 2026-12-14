import MomentError
import PrimeIntegral

namespace TwoSieve
open Finset Strict Real MeasureTheory
noncomputable section

structure Trial where
  s : Finset ℕ
  a : ℕ → ℝ
  b : ℕ → ℝ
  x : ℕ → ℝ
  δ : ℝ
  hδ : 0 < δ
  bounds : ∀ j ∈ s, δ ≤ a j ∧ a j < b j ∧ b j ≤ 1
  disj : (s : Set ℕ).PairwiseDisjoint (fun j => Set.Ico (a j) (b j))
  hx : ∀ j ∈ s, 0 ≤ x j ∧ x j ≤ 1

namespace Trial
variable (T : Trial)

def P (w : ℝ) := T.s.biUnion fun j => band (w^T.b j) (w^T.a j)
def value (t : ℝ) :=
  ∑ j ∈ T.s, if t ∈ Set.Ico (T.a j) (T.b j) then T.x j else 0
def φ (w : ℝ) (p : ℕ) := loc w p * T.value (loc w p)

def G := ∑ j ∈ T.s, 2*log (T.b j / T.a j)
def D := ∑ j ∈ T.s, (T.b j-T.a j)*T.x j
def Pq (μ : Measure ℝ) (u : ℝ) :=
  ∑ j ∈ T.s, ∫ t in T.a j..T.b j, T.x j * q μ (u-2*t)
def J (μ : Measure ℝ) (u : ℝ) :=
  ∑ j ∈ T.s, ∫ t in T.a j..T.b j, t * T.x j ^ 2 * q μ (u-2*t)
def K (μ : Measure ℝ) (u : ℝ) :=
  ∑ j ∈ T.s, ∑ k ∈ T.s, ∫ t in T.a j..T.b j, ∫ r in T.a k..T.b k,
    T.x j * T.x k * q μ (u-2*t-2*r)
def cost (L : ℕ → ℝ → ℝ) :=
  ∑ j ∈ T.s, ∫ t in T.a j..T.b j, t * T.x j ^ 2 / L j t

lemma value_eq {j : ℕ} {t : ℝ} (hj : j ∈ T.s) (ht : t ∈ Set.Ico (T.a j) (T.b j)) :
    T.value t = T.x j := by
  unfold value
  rw [sum_eq_single_of_mem j hj, ite_eq_left ht]
  exact fun k hk hkj => ite_eq_right fun h => Set.disjoint_left.mp (T.disj hk hj hkj) h ht

lemma subset {w : ℝ} (hw : 1 < w) : T.P w ⊆ primes w := by
  intro p hp
  obtain ⟨j,hj,hpj⟩ := mem_biUnion.mp hp
  exact prime_subset (rpow_le_self_of_one_le hw.le (T.bounds j hj).2.2) (mem_filter.mp hpj).1

lemma large {w : ℝ} (hw : 1 < w) (p : ℕ) (hp : p ∈ T.P w) : w ^ T.δ ≤ (p:ℝ) := by
  obtain ⟨j,hj,hpj⟩ := mem_biUnion.mp hp
  exact (rpow_le_rpow_of_exponent_le hw.le (T.bounds j hj).1).trans (band_lower hpj)

lemma phi_bounds {w : ℝ} (hw : 1 < w) (p : ℕ) (hp : p ∈ T.P w) :
    0 ≤ T.φ w p ∧ T.φ w p ≤ 1 := by
  have hl := loc_range hw (T.subset hw hp)
  obtain ⟨j,hj,hpj⟩ := mem_biUnion.mp hp
  rw [φ, T.value_eq (t := loc w p) hj (log_ratio_mem_band hw hpj)]
  exact ⟨mul_nonneg hl.1 (T.hx j hj).1, (mul_le_of_le_one_left (T.hx j hj).1 hl.2).trans
    (T.hx j hj).2⟩

end Trial
end
end TwoSieve
