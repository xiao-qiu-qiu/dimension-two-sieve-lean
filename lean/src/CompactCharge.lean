import DualBridge
import Envelope
import PrimeIntegral

namespace TwoSieve
open Real Filter Set Strict
open scoped Topology

variable {a b u B ε : ℝ} {L : ℝ → ℝ}

private theorem right_reference (hL : ContinuousOn L (Icc a b)) (hε : 0 < ε)
    (x : ℝ) (hx : x ∈ Icc a b) :
    ∃ y ∈ Icc a b, ∀ᶠ t in 𝓝[Icc a b] x, t ≤ y ∧ L t ≤ L y + ε := by
  rcases hx.2.eq_or_lt with hxb | hxb
  · refine ⟨x, hx, ?_⟩
    filter_upwards [self_mem_nhdsWithin, (hL x hx).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ hε))] with t ht h
    exact ⟨ht.2.trans_eq hxb.symm, h.le⟩
  have hright : 𝓝[>] x ≤ 𝓝[Icc a b] x := by
    apply le_inf nhdsWithin_le_nhds
    exact le_principal_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hxb)
      (fun _ ht => ⟨hx.1.trans ht.1.le, ht.2.le⟩))
  have hy := ((hL x hx).mono_left hright).eventually
    (lt_mem_nhds (sub_lt_self (L x) hε))
  obtain ⟨y, hxy, hLy⟩ := ((show ∀ᶠ y in 𝓝[>] x, y ∈ Ioo x b from Ioo_mem_nhdsGT hxb).and hy).exists
  refine ⟨y, ⟨hx.1.trans hxy.1.le, hxy.2.le⟩, ?_⟩
  have hclose : L x < L y + ε := sub_lt_iff_lt_add.mp hLy
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hxy.1),
    (hL x hx).eventually (gt_mem_nhds hclose)] with t ht hv
  exact ⟨le_of_lt ht, hv.le⟩

private theorem fixed_charge (hB : 2 ≤ B) (hl : ∀ t ∈ Icc a b, L t ≤ lower (u-t))
    (hε : 0 < ε) (y : ℝ) (hy : y ∈ Icc a b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ Z : ℝ, ∀ z : ℝ, Z ≤ z → ∀ d : Sample, Balanced B z d.g →
      ∀ p ∈ primes z, d.mainTerm z * d.g p * (L y-ε) - K * (d.oneFibre p).budget z (z^(u-y)) ≤
        mass d.s d.w (fun x => primes z ∩ d.hits x) {p} := by
  rcases le_or_gt (L y) 0 with hn | hp
  · refine ⟨0, le_rfl, 0, fun z _ d hg p hpe => ?_⟩
    rw [zero_mul, sub_zero]
    refine le_trans (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (d.mainTerm_nonneg hB hg) (hg.1 p hpe).1) (by linarith : L y-ε ≤ 0)) ?_
    exact Finset.sum_nonneg fun x hx => by split <;> simp [d.hw x hx]
  exact ((lower_admissible (u-y)).weaken (neg_le_neg (hl y hy))).oneFibre hp B hB ε hε

/-- Uniform singleton charges on a closed band, using reference levels to the right. -/
theorem compact_charge (hB : 2 ≤ B) (hL : ContinuousOn L (Icc a b))
    (hl : ∀ t ∈ Icc a b, L t ≤ lower (u-t)) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ Z : ℝ, ∀ z : ℝ, Z ≤ z → ∀ d : Sample, Balanced B z d.g →
      ∀ p ∈ primes z, log p / log z ∈ Icc a b →
        d.mainTerm z * d.g p * (L (log p / log z) - ε) -
          K * (d.oneFibre p).budget z (z^u / p) ≤
        mass d.s d.w (fun x => primes z ∩ d.hits x) {p} := by
  choose y hy hnear using right_reference hL (half_pos hε)
  let U := fun x hx => {t : ℝ | t ≤ y x hx ∧ L t ≤ L (y x hx) + ε/2}
  obtain ⟨F, hcover⟩ := isCompact_Icc.elim_nhdsWithin_subcover' U hnear
  choose K hK Z hZ using fun x : Icc a b =>
    fixed_charge hB hl (half_pos hε) (y x x.2) (hy x x.2)
  obtain ⟨C, hC⟩ := (F.finite_toSet.image K).bddAbove
  obtain ⟨W, hW⟩ := (F.finite_toSet.image Z).bddAbove
  refine ⟨max C 0, le_max_right _ _, max W 2, fun z hz d hg p hp ht => ?_⟩
  obtain ⟨x, hx, hxy, hclose⟩ := mem_iUnion₂.mp (hcover ht)
  have hz1 : 1 < z := lt_of_lt_of_le (by norm_num) (le_of_max_le_right hz)
  have hz0 := zero_lt_one.trans hz1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (prime_of_mem hp).pos
  have hpow : z^(u - y x x.2) ≤ z^u / (p : ℝ) := by
    rw [rpow_sub hz0]
    refine div_le_div_of_nonneg_left (by positivity) hp0 ?_
    rw [← log_le_log_iff hp0 (rpow_pos_of_pos hz0 _), log_rpow hz0]
    exact (div_le_iff₀ (log_pos hz1)).mp hxy
  have hz' : Z x ≤ z := (hW (mem_image_of_mem Z hx)).trans (le_of_max_le_left hz)
  refine le_trans ?_ (hZ x z hz' d hg p hp)
  refine sub_le_sub (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (d.mainTerm_nonneg hB hg) (hg.1 p hp).1)) ?_
  · linarith only [hclose]
  · exact mul_le_mul ((hC (mem_image_of_mem K hx)).trans (le_max_left _ _))
      ((d.oneFibre p).budget_mono le_rfl hpow) ((d.oneFibre p).budget_nonneg _ _) (le_max_right _ _)

end TwoSieve
