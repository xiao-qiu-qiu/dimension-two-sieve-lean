import Level

namespace TwoSieve
open Finset Real

theorem bernoulli_moments (P : Factors) (g f : ℕ → ℝ) (hg : ∀ p ∈ P, g p < 1) :
    (∑ d ∈ P.powerset, V P g * density (odds g) d) = 1 ∧
    (∑ d ∈ P.powerset, V P g * density (odds g) d * ∑ p ∈ d, f p) = ∑ p ∈ P, g p * f p := by
  induction P using Finset.induction_on with
  | empty => simp [density, V]
  | @insert p P hp ih =>
    obtain ⟨h1, h2⟩ := ih fun q hq => hg q (mem_insert_of_mem hq)
    have hn := (sub_pos.mpr (hg p (mem_insert_self p P))).ne'
    have ev : V (insert p P) g = (1 - g p) * V P g := prod_insert hp
    have ed (d : Factors) (hd : d ∈ P.powerset) : p ∉ d := fun h => hp (mem_powerset.mp hd h)
    have split (d : Factors) (hd : d ∈ P.powerset) :
        V (insert p P) g * density (odds g) (insert p d) = g p * (V P g * density (odds g) d) := by
      rw [ev, density, prod_insert (ed d hd), odds, density]
      field_simp
    constructor
    · rw [sum_powerset_insert hp, ← sum_add_distrib, ← h1]
      refine sum_congr rfl fun d hd => ?_
      rw [split d hd, ev]
      ring
    · rw [sum_powerset_insert hp, ← sum_add_distrib, sum_insert hp, ← h2]
      nth_rw 1 [← mul_one (g p * f p), ← h1, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun d hd => ?_
      rw [split d hd, sum_insert (ed d hd), ev]
      ring

theorem markov_lower (P : Factors) (g : ℕ → ℝ) (hp : ∀ p ∈ P, 1 ≤ p)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) (R : ℝ) (hR : 1 < R) :
    1 - (∑ p ∈ P, g p * log p) / log R ≤ V P g * normalizer (moduli P R) g := by
  obtain ⟨h1,h2⟩ := bernoulli_moments P g (fun p => log p) (fun p h => (hg p h).2)
  rw [← h2, ← h1, sum_div, ← sum_sub_distrib, normalizer, moduli, mul_sum, sum_filter]
  refine sum_le_sum fun d hd => ?_
  have hs := mem_powerset.mp hd
  have hm := mul_nonneg (show 0 ≤ V P g from prod_nonneg fun p h => sub_nonneg.mpr (hg p h).2.le)
    (density_odds_nonneg g d fun p h => hg p (hs h))
  have hone (p : ℕ) (h : p ∈ d) : (1 : ℝ) ≤ p := by exact_mod_cast hp p (hs h)
  have hlog := log_pos hR
  split
  · exact sub_le_self _ (div_nonneg (mul_nonneg hm (sum_nonneg fun p h => log_nonneg (hone p h))) hlog.le)
  next h =>
    have hl := log_le_log (zero_lt_one.trans hR) (le_of_not_gt h)
    rw [log_prod (fun p h => (zero_lt_one.trans_le (hone p h)).ne')] at hl
    exact sub_nonpos.mpr ((le_div_iff₀ hlog).mpr (mul_le_mul_of_nonneg_left hl hm))

end TwoSieve
