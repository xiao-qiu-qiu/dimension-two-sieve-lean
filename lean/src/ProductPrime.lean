import PrimeIntegral
import MomentApprox

/-! Product limits for logarithmic prime measures on half-open rectangles. -/

namespace TwoSieve
open Finset Real Filter MeasureTheory Strict
open scoped Topology

variable {ι : Type*} {l : Filter ι} {W : ι → ℝ} {G : ι → ℕ → ℝ} {B : ℝ}
variable {a b c d : ℝ} {F : ℝ → ℝ → ℝ}

private theorem continuous_inner_integral (hc : 0 < c) (hcd : c ≤ d)
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun x => ∫ y in c..d, 2/y * F x y) := by
  let H := fun x y : ℝ => 2 / max c y * F x y
  have hH : Continuous (Function.uncurry H) :=
    (continuous_const.div (continuous_const.max continuous_snd)
      (fun _ => (hc.trans_le (le_max_left _ _)).ne')).mul hF
  have he : (fun x => ∫ y in c..d, 2/y * F x y) = (fun x => ∫ y in c..d, H x y) := by
    funext x
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hcd]
    intro y hy
    simp only [H, max_eq_right hy.1]
  rw [he]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hH _ _

private theorem prime_inner_tendsto (hw : Tendsto W l atTop)
    (hg : ∀ᶠ i in l, Balanced B (W i) (G i)) (hc : 0 < c) (hcd : c ≤ d) (hd : d ≤ 1)
    (hF : Continuous (Function.uncurry F)) {X : ι → ℝ} {x : ℝ} (hx : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => ∑ r ∈ band (W i ^ d) (W i ^ c),
      G i r * F (X i) (loc (W i) r)) l (𝓝 (∫ y in c..d, 2/y * F x y)) := by
  have hfx : Continuous (F x) := hF.comp (continuous_const.prodMk continuous_id)
  refine prime_integral_uniform_tendsto (U := fun i r => F (X i) (loc (W i) r))
    hw hg tendsto_const_nhds tendsto_const_nhds (half_pos hc) (half_lt_self hc) hcd hd
    (Eventually.of_forall fun _ => ⟨hcd,hd⟩) hfx.continuousOn ?_
  intro ε hε
  have he : ∀ᶠ i in l, ∀ t ∈ Set.Icc c d, |F (X i) t - F x t| ≤ ε := by
    refine uniform_compact (P := fun i t => |F (X i) t - F x t| ≤ ε) fun t _ => ?_
    have h₁ : Tendsto (fun p : ι × ℝ => (X p.1, p.2)) (l ×ˢ 𝓝 t) (𝓝 (x,t)) :=
      (hx.comp tendsto_fst).prodMk_nhds tendsto_snd
    have h₂ := (((hF.tendsto (x,t)).comp h₁).sub ((hfx.tendsto t).comp tendsto_snd)).abs
    simp only [Function.uncurry_apply_pair, sub_self, abs_zero] at h₂
    exact h₂.eventually (ge_mem_nhds hε)
  filter_upwards [he, hw.eventually (eventually_gt_atTop 1)] with i hi hw' r hr
  exact hi _ (Set.Ico_subset_Icc_self (log_ratio_mem_band hw' hr))

/-- Rectangles may meet the diagonal or have zero width. -/
theorem product_prime_tendsto (hw : Tendsto W l atTop)
    (hg : ∀ᶠ i in l, Balanced B (W i) (G i))
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) (hc : 0 < c) (hcd : c ≤ d) (hd : d ≤ 1)
    (hF : Continuous (Function.uncurry F)) :
    Tendsto (fun i => ∑ p ∈ band (W i ^ b) (W i ^ a), ∑ r ∈ band (W i ^ d) (W i ^ c),
      G i p * G i r * F (loc (W i) p) (loc (W i) r)) l
      (𝓝 (∫ x in a..b, 2/x * ∫ y in c..d, 2/y * F x y)) := by
  let U := fun i x => ∑ r ∈ band (W i ^ d) (W i ^ c), G i r * F x (loc (W i) r)
  let J := fun x => ∫ y in c..d, 2/y * F x y
  have hJ : Continuous J := continuous_inner_integral hc hcd hF
  have he (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in l, ∀ x ∈ Set.Icc a b, |U i x - J x| ≤ ε := by
    refine uniform_compact (P := fun i x => |U i x - J x| ≤ ε) fun x _ => ?_
    have ht : Tendsto Prod.snd (l ×ˢ 𝓝 x) (𝓝 x) := tendsto_snd
    have hinner := prime_inner_tendsto (G := fun p => G p.1)
      (hw.comp (tendsto_fst (g := 𝓝 x))) (tendsto_fst.eventually hg) hc hcd hd hF ht
    have hh := (hinner.sub ((hJ.tendsto x).comp ht)).abs
    change Tendsto _ _ (𝓝 |J x - J x|) at hh
    rw [sub_self, abs_zero] at hh
    exact hh.eventually (ge_mem_nhds hε)
  refine (prime_integral_uniform_tendsto (U := fun i p => U i (loc (W i) p)) hw hg
    tendsto_const_nhds tendsto_const_nhds (half_pos ha) (half_lt_self ha) hab hb
    (Eventually.of_forall fun _ => ⟨hab,hb⟩) hJ.continuousOn ?_).congr' ?_
  · intro ε hε
    filter_upwards [he ε hε, hw.eventually (eventually_gt_atTop 1)] with i hi hw' p hp
    exact hi _ (Set.Ico_subset_Icc_self (log_ratio_mem_band hw' hp))
  · exact Eventually.of_forall fun i => sum_congr rfl fun p _ => by
      simp only [U, mul_sum, mul_assoc]

theorem disjoint_prime_bands {κ : Type*} (s : Finset κ) (a b : κ → ℝ)
    (hs : (s : Set κ).PairwiseDisjoint (fun j => Set.Ico (a j) (b j)))
    {w : ℝ} (hw : 1 < w) :
    (s : Set κ).PairwiseDisjoint (fun j => band (w ^ b j) (w ^ a j)) := by
  intro j hj k hk hjk
  exact Finset.disjoint_left.mpr fun p hp hq =>
    Set.disjoint_left.mp (hs hj hk hjk) (log_ratio_mem_band hw hp) (log_ratio_mem_band hw hq)

/-- Integrate a piecewise continuous kernel on two independent finite partitions.
Only the restrictions to the half-open rectangles enter the prime sums. -/
theorem product_prime_biUnion_tendsto {κ ν : Type*}
    (hw : Tendsto W l atTop) (hg : ∀ᶠ i in l, Balanced B (W i) (G i))
    (s : Finset κ) (t : Finset ν) (a b : κ → ℝ) (c d : ν → ℝ)
    (hs : ∀ j ∈ s, 0 < a j ∧ a j ≤ b j ∧ b j ≤ 1)
    (ht : ∀ k ∈ t, 0 < c k ∧ c k ≤ d k ∧ d k ≤ 1)
    (hsd : (s : Set κ).PairwiseDisjoint (fun j => Set.Ico (a j) (b j)))
    (htd : (t : Set ν).PairwiseDisjoint (fun k => Set.Ico (c k) (d k)))
    (H : ℝ → ℝ → ℝ) (f : κ → ν → ℝ → ℝ → ℝ)
    (hf : ∀ j ∈ s, ∀ k ∈ t, Continuous (Function.uncurry (f j k)))
    (heq : ∀ j ∈ s, ∀ k ∈ t, ∀ x ∈ Set.Ico (a j) (b j), ∀ y ∈ Set.Ico (c k) (d k),
      H x y = f j k x y) :
    Tendsto (fun i => ∑ p ∈ s.biUnion (fun j => band (W i ^ b j) (W i ^ a j)),
      ∑ r ∈ t.biUnion (fun k => band (W i ^ d k) (W i ^ c k)),
        G i p * G i r * H (loc (W i) p) (loc (W i) r)) l
      (𝓝 (∑ j ∈ s, ∑ k ∈ t, ∫ x in a j..b j, 2/x * ∫ y in c k..d k, 2/y * f j k x y)) := by
  have hl : Tendsto (fun i => ∑ j ∈ s, ∑ k ∈ t, ∑ p ∈ band (W i ^ b j) (W i ^ a j),
      ∑ r ∈ band (W i ^ d k) (W i ^ c k), G i p * G i r * f j k (loc (W i) p) (loc (W i) r))
      l (𝓝 (∑ j ∈ s, ∑ k ∈ t, ∫ x in a j..b j, 2/x * ∫ y in c k..d k, 2/y * f j k x y)) := by
    refine tendsto_finsetSum s fun j hj => tendsto_finsetSum t fun k hk => ?_
    obtain ⟨ha,hab,hb⟩ := hs j hj
    obtain ⟨hc,hcd,hd⟩ := ht k hk
    exact product_prime_tendsto hw hg ha hab hb hc hcd hd (hf j hj k hk)
  refine hl.congr' ?_
  filter_upwards [hw.eventually (eventually_gt_atTop 1)] with i hi
  rw [sum_biUnion (disjoint_prime_bands s a b hsd hi)]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_biUnion (disjoint_prime_bands t c d htd hi)]
  refine sum_congr rfl fun k hk => sum_congr rfl fun r hr => ?_
  rw [heq j hj k hk (loc (W i) p) (log_ratio_mem_band hi hp)
    (loc (W i) r) (log_ratio_mem_band hi hr)]

end TwoSieve
