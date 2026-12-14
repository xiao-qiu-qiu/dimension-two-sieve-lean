import StrictLevel
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Partial summation on half-open prime intervals and moving power cutoffs. -/

open Finset Filter Real MeasureTheory
open scoped Topology Interval

namespace TwoSieve
open Strict

private theorem kernel_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ x in a..b, x⁻¹ ^ 2) = a⁻¹ - b⁻¹ := by
  have h := integral_zpow (a := a) (b := b) (n := -2)
    (.inr ⟨by norm_num, Set.notMem_uIcc_of_lt ha hb⟩)
  norm_num [inv_pow] at h ⊢
  linarith only [h]

private theorem kernel_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun x : ℝ => x⁻¹ ^ 2) volume a b := by
  apply ContinuousOn.intervalIntegrable
  exact (continuousOn_inv₀.mono (Set.subset_compl_singleton_iff.mpr
    (Set.notMem_uIcc_of_lt ha hb))).pow 2

private theorem partial_summation (P : Finset ℕ) (g : ℕ → ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hy : ∀ p ∈ P, log p ∈ Set.Icc a b) :
    let F := fun x : ℝ => (∑ p ∈ P with log (p : ℕ) < x, g p * log p) * x⁻¹ ^ 2
    IntervalIntegrable F volume a b ∧
      (∫ x in a..b, F x) = (∑ p ∈ P, g p) - (∑ p ∈ P, g p * log p) * b⁻¹ := by
  let k := fun x : ℝ => x⁻¹ ^ 2
  let q := fun (p : ℕ) (x : ℝ) => (g p * log p) *
    (k x - Set.indicator {z | z ≤ log p} k x)
  have hi : IntervalIntegrable k volume a b := kernel_integrable ha (ha.trans_le hab)
  have hi' (p : ℕ) : IntervalIntegrable (Set.indicator {z | z ≤ log p} k) volume a b :=
    intervalIntegrable_iff.mpr (hi.def'.indicator measurableSet_Iic)
  have hq (p : ℕ) (_ : p ∈ P) : IntervalIntegrable (q p) volume a b :=
    (hi.sub (hi' p)).const_mul _
  have eq : (fun x : ℝ => (∑ p ∈ P with log (p : ℕ) < x, g p * log p) * x⁻¹ ^ 2) =
      (fun x => ∑ p ∈ P, q p x) := by
    funext x
    rw [sum_filter, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : log p < x
    · simp [q, k, Set.indicator, h, not_le.mpr h]
    · simp [q, k, Set.indicator, h, le_of_not_gt h]
  dsimp only
  rw [eq]
  constructor
  · rw [show (fun x => ∑ p ∈ P, q p x) = ∑ p ∈ P, q p by ext x; simp]
    exact IntervalIntegrable.sum P hq
  rw [intervalIntegral.integral_finsetSum hq, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  have hp0 := ha.trans_le (hy p hp).1
  dsimp only [q]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi (hi' p),
    intervalIntegral.integral_indicator (hy p hp), kernel_integral ha (ha.trans_le hab),
    kernel_integral ha hp0]
  field_simp
  ring

private theorem log_band_estimate (P : Finset ℕ) (g : ℕ → ℝ) {a b E : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hy : ∀ p ∈ P, log p ∈ Set.Ico a b)
    (hE : ∀ x ∈ Set.Icc a b,
      |(∑ p ∈ P with log (p : ℕ) < x, g p * log p) - 2 * (x-a)| ≤ E) :
    |(∑ p ∈ P, g p) - 2 * log (b/a)| ≤ E / a := by
  have hb := ha.trans_le hab
  have he := hE b ⟨hab, le_rfl⟩
  rw [filter_true_of_mem (fun p hp => (hy p hp).2)] at he
  obtain ⟨hF, hi⟩ := partial_summation P g ha hab (fun p hp => ⟨(hy p hp).1, (hy p hp).2.le⟩)
  have hk := kernel_integrable ha hb
  have hinv : IntervalIntegrable (fun x : ℝ => x⁻¹) volume a b :=
    (continuousOn_inv₀.mono (Set.subset_compl_singleton_iff.mpr
      (Set.notMem_uIcc_of_lt ha hb))).intervalIntegrable
  have hd := hF.sub ((hinv.const_mul 2).sub (hk.const_mul (2*a)))
  have hdiff := (intervalIntegral.abs_integral_le_integral_abs hab).trans
    (intervalIntegral.integral_mono_on hab hd.abs (hk.const_mul E) (by
      intro x hx
      have hx0 := ha.trans_le hx.1
      rw [show 2 * x⁻¹ - 2 * a * x⁻¹ ^ 2 = 2 * (x - a) * x⁻¹ ^ 2 by field_simp,
        ← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg x⁻¹)]
      exact mul_le_mul_of_nonneg_right (hE x hx) (sq_nonneg _)))
  rw [intervalIntegral.integral_sub hF ((hinv.const_mul 2).sub (hk.const_mul (2*a))),
    intervalIntegral.integral_sub (hinv.const_mul 2) (hk.const_mul (2*a)), hi,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, kernel_integral ha hb, integral_inv_of_pos ha hb] at hdiff
  have hend := mul_le_mul_of_nonneg_right he (inv_nonneg.mpr hb.le)
  rw [← abs_of_pos (inv_pos.mpr hb), ← abs_mul, abs_of_pos (inv_pos.mpr hb)] at hend
  rw [abs_le] at hdiff hend ⊢
  rw [div_eq_mul_inv E a]
  constructor <;> linarith only [hdiff.1, hdiff.2, hend.1, hend.2,
    mul_inv_cancel₀ ha.ne', mul_inv_cancel₀ hb.ne']

variable {B w u v : ℝ} {g : ℕ → ℝ}

/-- The error remains uniform even for arbitrarily short half-open intervals. -/
theorem prime_band_bound (hg : Balanced B w g) (hu : 2 ≤ u) (huv : u ≤ v) (hv : v ≤ w) :
    |(∑ p ∈ band v u, g p) - 2 * log (log v / log u)| ≤ 2 * B / log u := by
  have hu0 : 0 < u := by linarith
  have hv0 := hu0.trans_le huv
  have hpp (p : ℕ) (hp : p ∈ band v u) : (0 : ℝ) < p := hu0.trans_le (band_lower hp)
  refine log_band_estimate _ _ (log_pos (by linarith)) (log_le_log hu0 huv) ?_ ?_
  · intro p hp
    exact ⟨log_le_log hu0 (band_lower hp), (log_lt_log_iff (hpp p hp) hv0).mpr
      (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1))⟩
  intro x hx
  have hxu := (log_le_iff_le_exp hu0).mp hx.1
  have hxv := (le_log_iff_exp_le hv0).mp hx.2
  have hfilter : (band v u).filter (fun p : ℕ => log p < x) = band (exp x) u := by
    ext p
    constructor
    · intro hp
      obtain ⟨h, hx'⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr
        ((log_lt_iff_lt_exp (hpp p h)).mp hx')), prime_of_mem (mem_filter.mp h).1⟩,
        (mem_filter.mp h).2⟩
    · intro hp
      obtain ⟨h, hu'⟩ := mem_filter.mp hp
      have h' : p ∈ band v u := mem_filter.mpr ⟨prime_subset hxv h, hu'⟩
      exact mem_filter.mpr ⟨h', (log_lt_iff_lt_exp (hpp p h')).mpr
        (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp h).1))⟩
  rw [hfilter]
  have he := sum_filter_add_sum_filter_not (primes (exp x)) (· < ⌈u⌉₊) (fun p => g p * log p)
  simp only [not_lt] at he
  change (∑ p ∈ earlier (primes (exp x)) ⌈u⌉₊, g p * log p) +
    (∑ p ∈ band (exp x) u, g p * log p) = _ at he
  rw [lower_part hxu] at he
  have h1 := abs_le.mp (hg.2 u hu (huv.trans hv))
  have h2 := abs_le.mp (hg.2 (exp x) (hu.trans hxu) (hxv.trans hv))
  rw [log_exp] at h2
  rw [abs_le]
  constructor <;> linarith only [he, h1.1, h1.2, h2.1, h2.2]

private theorem log_V_band (hB : 2 ≤ B) (hg : Balanced B w g) (hu : B < u)
    (huv : u ≤ v) (hv : v ≤ w) :
    let S := ∑ p ∈ band v u, g p
    let L := log (V (primes u) g / V (primes v) g)
    S ≤ L ∧ L ≤ S / (1 - B/u) := by
  have hB0 : 0 < B := by linarith
  have hu0 := hB0.trans hu
  have hden : 0 < 1 - B/u := sub_pos.mpr ((div_lt_one hu0).mpr hu)
  have hgood (p : ℕ) (hp : p ∈ band v u) := good hB hg p (prime_subset hv (mem_filter.mp hp).1)
  have hvpos : 0 < V (primes u) g := prod_pos fun p hp =>
    sub_pos.mpr (good hB hg p (prime_subset (huv.trans hv) hp)).2
  have hpos (p : ℕ) (hp : p ∈ band v u) := sub_pos.mpr (hgood p hp).2
  have hband : 0 < V (band v u) g := prod_pos hpos
  have heq : log (V (primes u) g / V (primes v) g) = ∑ p ∈ band v u, -log (1-g p) := by
    rw [split_V huv, log_div hvpos.ne' (mul_pos hvpos hband).ne', log_mul hvpos.ne' hband.ne',
      sum_neg_distrib, sub_add_cancel_left]
    exact congrArg Neg.neg (log_prod fun p hp => (hpos p hp).ne')
  dsimp only
  rw [heq, sum_div]
  constructor
  · exact sum_le_sum fun p hp => by linarith only [log_le_sub_one_of_pos (hpos p hp)]
  refine sum_le_sum fun p hp => ?_
  have hle : g p ≤ B/u := ((hg.1 p (prime_subset hv (mem_filter.mp hp).1)).2.trans
    (min_le_left _ _)).trans (div_le_div_of_nonneg_left hB0.le hu0 (band_lower hp))
  calc
    _ ≤ (1 - g p)⁻¹ - 1 := by linarith only [one_sub_inv_le_log_of_pos (hpos p hp)]
    _ = g p / (1 - g p) := by have := hpos p hp; field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_left (hgood p hp).1 hden (sub_le_sub_left hle _)

section Limits

variable {ι : Type*} {l : Filter ι} {W a b : ι → ℝ} {G : ι → ℕ → ℝ} {α β : ℝ}

private theorem lower_cutoff_tendsto (hw : Tendsto W l atTop) (ha : Tendsto a l (𝓝 α))
    (hα : 0 < α) : Tendsto (fun i => W i ^ a i) l atTop := by
  have hhalf := half_pos hα
  refine tendsto_atTop_mono' l ?_ ((tendsto_rpow_atTop hhalf).comp hw)
  filter_upwards [hw.eventually (eventually_ge_atTop 1), ha.eventually (lt_mem_nhds
    (half_lt_self hα))] with i hi hai
  exact Real.rpow_le_rpow_of_exponent_le hi (le_of_lt hai)

/-- Moving power cutoffs, including coincident limiting exponents. -/
theorem prime_band_tendsto (hw : Tendsto W l atTop) (hg : ∀ᶠ i in l, Balanced B (W i) (G i))
    (ha : Tendsto a l (𝓝 α)) (hb : Tendsto b l (𝓝 β)) (hα : 0 < α) (hβ : 0 < β)
    (hab : ∀ᶠ i in l, a i ≤ b i ∧ b i ≤ 1) :
    Tendsto (fun i => ∑ p ∈ band (W i ^ b i) (W i ^ a i), G i p) l
      (𝓝 (2 * log (β/α))) := by
  have hu := lower_cutoff_tendsto hw ha hα
  have ht : Tendsto (fun i => 2 * log (b i / a i)) l (𝓝 (2 * log (β/α))) :=
    tendsto_const_nhds.mul ((hb.div ha hα.ne').log (div_pos hβ hα).ne')
  have herr : Tendsto (fun i => 2 * B / log (W i ^ a i)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hu)
  have hbound : ∀ᶠ i in l, |(∑ p ∈ band (W i ^ b i) (W i ^ a i), G i p) -
      2 * log (b i / a i)| ≤ 2 * B / log (W i ^ a i) := by
    filter_upwards [hw.eventually (eventually_gt_atTop 1), hg, hab,
      hu.eventually (eventually_ge_atTop 2)] with i hi hgi habi hui
    have h := prime_band_bound hgi hui (Real.rpow_le_rpow_of_exponent_le hi.le habi.1)
      (Real.rpow_le_self_of_one_le hi.le habi.2)
    have hi0 := zero_lt_one.trans hi
    rw [log_rpow hi0]
    rwa [log_rpow hi0, log_rpow hi0, mul_div_mul_right _ _ (log_pos hi).ne'] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using ht.sub herr)
    (by simpa using ht.add herr) ?_ ?_
  · filter_upwards [hbound] with i hi
    linarith only [(abs_le.mp hi).1]
  · filter_upwards [hbound] with i hi
    linarith only [(abs_le.mp hi).2]

/-- The quotient of the two sieve products, for the same moving power cutoffs. -/
theorem prime_V_ratio_tendsto (hB : 2 ≤ B) (hw : Tendsto W l atTop)
    (hg : ∀ᶠ i in l, Balanced B (W i) (G i))
    (ha : Tendsto a l (𝓝 α)) (hb : Tendsto b l (𝓝 β)) (hα : 0 < α) (hβ : 0 < β)
    (hab : ∀ᶠ i in l, a i ≤ b i ∧ b i ≤ 1) :
    Tendsto (fun i => V (primes (W i ^ a i)) (G i) / V (primes (W i ^ b i)) (G i)) l
      (𝓝 ((β/α)^2)) := by
  have hsum := prime_band_tendsto hw hg ha hb hα hβ hab
  have hu := lower_cutoff_tendsto hw ha hα
  have hden : Tendsto (fun i => 1 - B / W i ^ a i) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := B)).div_atTop hu)
  have hbounds := (hw.eventually (eventually_gt_atTop 1)).and (hg.and
    (hab.and (hu.eventually (eventually_gt_atTop B))))
  have hlog : Tendsto (fun i => log (V (primes (W i ^ a i)) (G i) /
      V (primes (W i ^ b i)) (G i))) l (𝓝 (2 * log (β/α))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hsum
      (by simpa using hsum.div hden one_ne_zero) ?_ ?_
    · filter_upwards [hbounds] with i hi
      obtain ⟨hi, hgi, ⟨hab', hb'⟩, hui⟩ := hi
      exact (log_V_band hB hgi hui (Real.rpow_le_rpow_of_exponent_le hi.le hab')
        (Real.rpow_le_self_of_one_le hi.le hb')).1
    · filter_upwards [hbounds] with i hi
      obtain ⟨hi, hgi, ⟨hab', hb'⟩, hui⟩ := hi
      exact (log_V_band hB hgi hui (Real.rpow_le_rpow_of_exponent_le hi.le hab')
        (Real.rpow_le_self_of_one_le hi.le hb')).2
  have hlim := (Real.continuous_exp.tendsto _).comp hlog
  rw [show exp (2 * log (β/α)) = (β/α)^2 by
    rw [two_mul, Real.exp_add, Real.exp_log (div_pos hβ hα), sq] ] at hlim
  refine hlim.congr' ?_
  filter_upwards [hbounds] with i hi
  obtain ⟨hi, hgi, ⟨hab', hb'⟩, _⟩ := hi
  have hpos (t : ℝ) (ht : t ≤ 1) : 0 < V (primes (W i ^ t)) (G i) :=
    prod_pos fun p hp => sub_pos.mpr (good hB hgi p
      (prime_subset (Real.rpow_le_self_of_one_le hi.le ht) hp)).2
  exact exp_log (div_pos (hpos _ (hab'.trans hb')) (hpos _ hb'))

theorem prime_band_fixed (hw : Tendsto W l atTop) (hg : ∀ᶠ i in l, Balanced B (W i) (G i))
    (hα : 0 < α) (hab : α ≤ β) (hb : β ≤ 1) :
    Tendsto (fun i => ∑ p ∈ band (W i ^ β) (W i ^ α), G i p) l
      (𝓝 (2 * log (β/α))) :=
  prime_band_tendsto hw hg tendsto_const_nhds tendsto_const_nhds hα (hα.trans_le hab)
    (Eventually.of_forall fun _ => ⟨hab, hb⟩)

theorem prime_V_ratio_fixed (hB : 2 ≤ B) (hw : Tendsto W l atTop)
    (hg : ∀ᶠ i in l, Balanced B (W i) (G i)) (hα : 0 < α) (hab : α ≤ β) (hb : β ≤ 1) :
    Tendsto (fun i => V (primes (W i ^ α)) (G i) / V (primes (W i ^ β)) (G i)) l
      (𝓝 ((β/α)^2)) :=
  prime_V_ratio_tendsto hB hw hg tendsto_const_nhds tendsto_const_nhds hα (hα.trans_le hab)
    (Eventually.of_forall fun _ => ⟨hab, hb⟩)

end Limits
end TwoSieve
