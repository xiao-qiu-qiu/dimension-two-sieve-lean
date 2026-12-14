import Markov
import StrictLevel
import ApplySieve

/-! The independent finite sample realizes every intersection exactly. -/

namespace TwoSieve
open Finset
noncomputable section

def modelWeight (P : Factors) (g : ℕ → ℝ) (d : Factors) : ℝ :=
  V P g * density (odds g) d

variable {P d : Factors} {g : ℕ → ℝ}

theorem model_nonneg (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) :
    ∀ d ∈ P.powerset, 0 ≤ modelWeight P g d := by
  intro d hd
  exact mul_nonneg (prod_nonneg fun p hp => sub_nonneg.mpr (hg p hp).2.le)
    (density_odds_nonneg g d fun p hp => hg p (mem_powerset.mp hd hp))

private lemma model_split (hg : ∀ p ∈ P, g p < 1) (hd : d ⊆ P)
    {e : Factors} (he : e ⊆ P \ d) :
    modelWeight P g (d ∪ e) = density g d * modelWeight (P \ d) g e := by
  have hv : V P g = V d g * V (P \ d) g := by
    unfold V
    rw [mul_comm, prod_sdiff hd]
  have hde : Disjoint d e := disjoint_left.mpr fun _ hp h => (mem_sdiff.mp (he h)).2 hp
  have hx : V d g * density (odds g) d = density g d := by
    unfold V density
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    rw [odds, mul_div_cancel₀ _ (sub_pos.mpr (hg p (hd hp))).ne']
  rw [modelWeight, modelWeight, hv, ← hx, density, prod_union hde, density, density]
  ring

theorem model_intersection (hg : ∀ p ∈ P, g p < 1) (hd : d ⊆ P) :
    intersectionMass P.powerset (modelWeight P g) id d = density g d := by
  have hn := (bernoulli_moments (P \ d) g (fun _ => 0)
    (fun p hp => hg p (mem_sdiff.mp hp).1)).1
  unfold intersectionMass
  rw [← sum_filter]
  symm
  calc
    _ = ∑ e ∈ (P \ d).powerset, density g d * modelWeight (P \ d) g e := by
      rw [← mul_sum, show ∑ e ∈ (P \ d).powerset, modelWeight (P \ d) g e = 1 from hn, mul_one]
    _ = _ := by
      refine sum_bij (fun e _ => d ∪ e) ?_ ?_ ?_ ?_
      · intro e he
        exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset hd
          ((mem_powerset.mp he).trans sdiff_subset)), subset_union_left⟩
      · intro e he f hf heq
        have hu (t : Factors) (ht : t ∈ (P \ d).powerset) : (d ∪ t) \ d = t := by
          ext p
          have hnot : p ∈ t → p ∉ d := fun h => (mem_sdiff.mp (mem_powerset.mp ht h)).2
          simp only [mem_sdiff, mem_union]
          grind
        exact (hu e he).symm.trans ((congrArg (· \ d) heq).trans (hu f hf))
      · intro t ht
        obtain ⟨hP, hdt⟩ := mem_filter.mp ht
        exact ⟨t \ d, mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hP) (Subset.refl _)),
          union_sdiff_of_subset hdt⟩
      · intro e he
        exact (model_split hg hd (mem_powerset.mp he)).symm

theorem model_remainder (hg : ∀ p ∈ P, g p < 1) (Y : ℝ) :
    remainder (moduli P Y) (fun d =>
      intersectionMass P.powerset (modelWeight P g) id d - 1 * density g d) = 0 := by
  refine sum_eq_zero fun d hd => ?_
  simp [model_intersection hg (mem_moduli.mp hd).1]

theorem model_survivors (P : Factors) (g : ℕ → ℝ) :
    survivors P.powerset (modelWeight P g) id P = V P g := by
  unfold survivors
  rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset P))]
  · simp [modelWeight, density]
  intro d hd hne
  apply ite_eq_right
  intro h
  obtain ⟨p, hp⟩ := nonempty_iff_ne_empty.mpr hne
  exact disjoint_left.mp h (mem_powerset.mp hd hp) hp

/-- A single absolute dimension constant and one local density work for every cutoff. -/
theorem exists_model : ∃ B : ℝ, 2 ≤ B ∧ ∃ g : ℕ → ℝ, ∀ z : ℝ,
    Balanced B z g ∧ 0 < V (primes z) g ∧
    (∀ d ∈ (primes z).powerset, 0 ≤ modelWeight (primes z) g d) ∧
    (∀ d ⊆ primes z, intersectionMass (primes z).powerset (modelWeight (primes z) g) id d =
      density g d) ∧
    (∀ Y : ℝ, remainder (moduli (primes z) Y) (fun d =>
      intersectionMass (primes z).powerset (modelWeight (primes z) g) id d -
        1 * density g d) = 0) ∧
    survivors (primes z).powerset (modelWeight (primes z) g) id (primes z) = V (primes z) g := by
  obtain ⟨C, hC⟩ := DimensionTwoSieve.mertens_two
  let g := fun p : ℕ => if p = 2 then (1:ℝ)/2 else 2/(p:ℝ)
  have hB : (2:ℝ) ≤ max 3 C := (by norm_num : (2:ℝ) ≤ 3).trans (le_max_left _ _)
  refine ⟨max 3 C, hB, g, fun z => ?_⟩
  have hg : Balanced (max 3 C) z g := by
    refine ⟨?_, fun t ht _ => (hC t ht).trans (le_max_right _ _)⟩
    intro p hp
    obtain ⟨hl, hu⟩ := DimensionTwoSieve.two_density_bounds (Strict.prime_of_mem hp)
    refine ⟨hl, hu.trans (min_le_min ?_ ?_)⟩
    · exact div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
    · exact sub_le_sub_left (one_div_le_one_div_of_le (by norm_num) (le_max_left _ _)) _
  have hlt (p : ℕ) (hp : p ∈ primes z) := (Strict.good hB hg p hp).2
  exact ⟨hg, prod_pos fun p hp => sub_pos.mpr (hlt p hp), model_nonneg (Strict.good hB hg),
    fun _ hd => model_intersection hlt hd, model_remainder hlt, model_survivors _ _⟩

end
end TwoSieve
