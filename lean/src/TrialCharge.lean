import Trial
import CompactCharge

namespace TwoSieve.Trial
open Finset Strict
noncomputable section

variable (T : Trial) {u B ε : ℝ} {L : ℕ → ℝ → ℝ}

def price (L : ℕ → ℝ → ℝ) (t : ℝ) :=
  ∑ j ∈ T.s, if t ∈ Set.Ico (T.a j) (T.b j) then L j t else 0

lemma price_eq (L : ℕ → ℝ → ℝ) (j : ℕ) (hj : j ∈ T.s) (t : ℝ)
    (ht : t ∈ Set.Ico (T.a j) (T.b j)) : T.price L t = L j t := by
  unfold price
  rw [sum_eq_single_of_mem j hj, ite_eq_left ht]
  exact fun k hk hkj => ite_eq_right fun h => Set.disjoint_left.mp (T.disj hk hj hkj) h ht

lemma price_pos (hpos : ∀ j ∈ T.s, ∀ t ∈ Set.Icc (T.a j) (T.b j), 0 < L j t)
    {z : ℝ} (hz : 1 < z) (p : ℕ) (hp : p ∈ T.P z) : 0 < T.price L (loc z p) := by
  obtain ⟨j,hj,hpj⟩ := mem_biUnion.mp hp
  have ht := log_ratio_mem_band hz hpj
  rw [T.price_eq L j hj (loc z p) ht]
  exact hpos j hj _ ⟨ht.1,ht.2.le⟩

theorem uniform_charge (hB : 2 ≤ B)
    (hL : ∀ j ∈ T.s, ContinuousOn (L j) (Set.Icc (T.a j) (T.b j)))
    (hl : ∀ j ∈ T.s, ∀ t ∈ Set.Icc (T.a j) (T.b j), L j t ≤ lower (u-t))
    (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ Z : ℝ, ∀ z : ℝ, Z ≤ z → ∀ d : Sample, Balanced B z d.g →
      ∀ p ∈ T.P z, d.mainTerm z * d.g p * (T.price L (loc z p) - ε) -
        K * (d.oneFibre p).budget z (z^u / p) ≤
        mass d.s d.w (fun x => primes z ∩ d.hits x) {p} := by
  have hh (j : T.s) := compact_charge hB (hL j j.2) (hl j j.2) he
  choose C hC W hW using hh
  obtain ⟨K,hK⟩ := (Set.finite_range C).bddAbove
  obtain ⟨Z,hZ⟩ := (Set.finite_range W).bddAbove
  refine ⟨max K 0,le_max_right _ _,max Z 2,fun z hz d hg p hp => ?_⟩
  have hz1 : 1 < z := lt_of_lt_of_le (by norm_num) (le_of_max_le_right hz)
  have hpz := T.subset hz1 hp
  obtain ⟨j,hj,hpj⟩ := mem_biUnion.mp hp
  let i : T.s := ⟨j,hj⟩
  have ht := log_ratio_mem_band hz1 hpj
  have h := hW i z ((hZ (Set.mem_range_self i)).trans (le_of_max_le_left hz)) d hg p hpz
    ⟨ht.1,ht.2.le⟩
  rw [T.price_eq L j hj (loc z p) ht]
  refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
    ((hK (Set.mem_range_self i)).trans (le_max_left K 0))
    ((d.oneFibre p).budget_nonneg z (z^u/p))) _) ?_
  exact h

end
end TwoSieve.Trial
