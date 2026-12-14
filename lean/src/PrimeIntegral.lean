import PrimeMeasure

/-! Continuous tests against the logarithmic prime measure, with moving endpoints. -/

open Finset Real Filter MeasureTheory
open scoped Topology

namespace TwoSieve
open Strict

private lemma band_add {u v w : ℝ} (hu : u ≤ v) (hv : v ≤ w) (f : ℕ → ℝ) :
    (∑ p ∈ band v u, f p) + (∑ p ∈ band w v, f p) = ∑ p ∈ band w u, f p := by
  have h := sum_filter_add_sum_filter_not (band w u) (· < ⌈v⌉₊) f
  simp only [not_lt] at h
  have hl : (band w u).filter (· < ⌈v⌉₊) = band v u := by
    ext p
    simp only [band, primes, mem_filter, mem_range, Nat.lt_ceil, Nat.ceil_le]
    exact ⟨fun h => ⟨⟨h.2, h.1.1.2⟩, h.1.2⟩,
      fun h => ⟨⟨⟨h.1.1.trans_le hv, h.1.2⟩, h.2⟩, h.1.1⟩⟩
  have hr : (band w u).filter (⌈v⌉₊ ≤ ·) = band w v := by
    ext p
    simp only [band, mem_filter, Nat.ceil_le]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hu.trans h.2⟩, h.2⟩⟩
  rwa [hl, hr] at h

variable {δ α β : ℝ} {F : ℝ → ℝ}

private lemma test_integrable (hδ : 0 < δ) (hF : ContinuousOn F (Set.Icc δ 1))
    (hα : δ ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    IntervalIntegrable (fun t => 2/t * F t) volume α β := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hαβ]
  have hsub := Set.Icc_subset_Icc hα hβ
  exact (continuousOn_const.div continuousOn_id (fun t ht =>
    (hδ.trans_le (hsub ht).1).ne')).mul (hF.mono hsub)

private lemma test_const (hα : 0 < α) (hαβ : α ≤ β) (c : ℝ) :
    (∫ t in α..β, 2/t * c) = 2 * log (β/α) * c := by
  simp_rw [div_eq_mul_inv (2 : ℝ)]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    integral_inv_of_pos hα (hα.trans_le hαβ)]

private lemma test_error (hδ : 0 < δ) (hF : ContinuousOn F (Set.Icc δ 1))
    (hα : δ ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) {c e : ℝ}
    (hclose : ∀ t ∈ Set.Icc α β, |F t - c| ≤ e) :
    |(∫ t in α..β, 2/t * F t) - 2 * log (β/α) * c| ≤ 2 * log (β/α) * e := by
  have hc (x : ℝ) := test_integrable (F := fun _ => x) hδ continuousOn_const hα hαβ hβ
  have hpos := hδ.trans_le hα
  have hmul (t : ℝ) (ht : t ∈ Set.Icc α β) : 0 ≤ 2/t :=
    div_nonneg (by norm_num) (hpos.trans_le ht.1).le
  have hi := test_integrable hδ hF hα hαβ hβ
  have hl := intervalIntegral.integral_mono_on hαβ (hc (c-e)) hi fun t ht =>
    mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp (hclose t ht)).1]) (hmul t ht)
  have hu := intervalIntegral.integral_mono_on hαβ hi (hc (c+e)) fun t ht =>
    mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp (hclose t ht)).2]) (hmul t ht)
  rw [test_const hpos hαβ] at hl hu
  rw [abs_le]
  constructor <;> linarith only [hl, hu]

variable {ι : Type*} {l : Filter ι} {W a b : ι → ℝ} {G : ι → ℕ → ℝ} {B : ℝ}

private lemma sum_error {P : Finset ℕ} {g f : ℕ → ℝ} {c e : ℝ}
    (hg : ∀ p ∈ P, 0 ≤ g p) (h : ∀ p ∈ P, |f p - c| ≤ e) :
    |(∑ p ∈ P, g p * f p) - (∑ p ∈ P, g p) * c| ≤ (∑ p ∈ P, g p) * e := by
  rw [sum_mul, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hg p hp)]
  exact mul_le_mul_of_nonneg_left (h p hp) (hg p hp)

lemma log_ratio_mem_band {w u v : ℝ} (hw : 1 < w) {p : ℕ} (hp : p ∈ band (w^v) (w^u)) :
    log p / log w ∈ Set.Ico u v := by
  have hw0 := zero_lt_one.trans hw
  have hp0 := (Real.rpow_pos_of_pos hw0 u).trans_le (band_lower hp)
  rw [Set.mem_Ico, le_div_iff₀ (log_pos hw), div_lt_iff₀ (log_pos hw),
    ← log_rpow hw0, ← log_rpow hw0]
  exact ⟨log_le_log (by positivity) (band_lower hp),
    (log_lt_log_iff hp0 (by positivity)).mpr
      (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp (mem_filter.mp hp).1).1))⟩

private lemma local_test (hw : Tendsto W l atTop) (hg : ∀ᶠ i in l, Balanced B (W i) (G i))
    (ha : Tendsto a l (𝓝 α)) (hb : Tendsto b l (𝓝 β))
    (hδ : 0 < δ) (hα : δ < α) (hαβ : α ≤ β) (hβ : β ≤ 1)
    (hab : ∀ᶠ i in l, a i ≤ b i ∧ b i ≤ 1) (hF : ContinuousOn F (Set.Icc δ 1))
    {r e : ℝ} (hr : 0 < r) (hl : β - α < r)
    (hclose : ∀ x ∈ Set.Icc δ 1, ∀ y ∈ Set.Icc δ 1, dist x y < r → dist (F x) (F y) < e)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ i in l, |(∑ p ∈ band (W i ^ b i) (W i ^ a i), G i p * F (log p / log (W i))) -
      ∫ t in α..β, 2/t * F t| ≤ 2 * e * (2 * log (β/α)) + η := by
  let M := 2 * log (β/α)
  let S := fun i => ∑ p ∈ band (W i ^ b i) (W i ^ a i), G i p
  have hS : Tendsto S l (𝓝 M) := prime_band_tendsto hw hg ha hb (hδ.trans hα)
    ((hδ.trans hα).trans_le hαβ) hab
  have he := (hS.mul_const e).add (((hS.mul_const (F α)).sub_const (M * F α)).abs)
  rw [sub_self, abs_zero, add_zero] at he
  have hu (t : ℝ) (ht : t ∈ Set.Icc δ 1) (ht' : α-r < t) (ht'' : t < α+r) :
      |F t - F α| ≤ e := by
    have h := hclose t ht α ⟨hα.le, hαβ.trans hβ⟩ (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq] at h
    exact h.le
  have hi := test_error hδ hF hα.le hαβ hβ (c := F α) (e := e) (fun t ht =>
    hu t (Set.Icc_subset_Icc hα.le hβ ht) (by linarith [ht.1]) (by linarith [ht.2]))
  filter_upwards [hw.eventually (eventually_gt_atTop 1), hg, hab,
    ha.eventually (lt_mem_nhds hα), ha.eventually (lt_mem_nhds (show α-r < α by linarith)),
    hb.eventually (gt_mem_nhds (show β < α+r by linarith)),
    he.eventually (gt_mem_nhds (lt_add_of_pos_right (M * e) hη))] with
    i hiw hgi habi hid hia hib hie
  have hsum := sum_error (P := band (W i ^ b i) (W i ^ a i)) (g := G i)
    (f := fun p => F (log p / log (W i))) (c := F α) (e := e)
    (fun p hp => (hgi.1 p (prime_subset (rpow_le_self_of_one_le hiw.le habi.2)
      (mem_filter.mp hp).1)).1) (by
      intro p hp
      obtain ⟨hl, hr'⟩ := log_ratio_mem_band hiw hp
      exact hu _ ⟨hid.le.trans hl, hr'.le.trans habi.2⟩ (hia.trans_le hl) (hr'.trans hib))
  have he' : S i * e + |S i * F α - M * F α| < M * e + η := hie
  unfold S M at he'
  rw [abs_le] at hi hsum ⊢
  constructor <;> linarith only [hi.1, hi.2, hsum.1, hsum.2, he',
    le_abs_self ((∑ p ∈ band (W i ^ b i) (W i ^ a i), G i p) * F α - 2 * log (β/α) * F α),
    neg_le_abs ((∑ p ∈ band (W i ^ b i) (W i ^ a i), G i p) * F α - 2 * log (β/α) * F α)]

private lemma split_test (hw : Tendsto W l atTop) (hg : ∀ᶠ i in l, Balanced B (W i) (G i))
    (ha : Tendsto a l (𝓝 α)) (hb : Tendsto b l (𝓝 β))
    (hδ : 0 < δ) (hα : δ < α) (hαβ : α ≤ β) (hβ : β ≤ 1)
    (hab : ∀ᶠ i in l, a i ≤ b i ∧ b i ≤ 1) (hF : ContinuousOn F (Set.Icc δ 1))
    {r e : ℝ} (hr : 0 < r)
    (hclose : ∀ x ∈ Set.Icc δ 1, ∀ y ∈ Set.Icc δ 1, dist x y < r → dist (F x) (F y) < e)
    (n : ℕ) (hl : β - α < 2^n * r) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ i in l, |(∑ p ∈ band (W i ^ b i) (W i ^ a i), G i p * F (log p / log (W i))) -
      ∫ t in α..β, 2/t * F t| ≤ 2 * e * (2 * log (β/α)) + η := by
  induction n generalizing α β a b η with
  | zero =>
    rw [pow_zero, one_mul] at hl
    exact local_test hw hg ha hb hδ hα hαβ hβ hab hF hr hl hclose η hη
  | succ n ih =>
    let c := fun i => (a i + b i) / 2
    let γ := (α + β) / 2
    have hc : Tendsto c l (𝓝 γ) := (ha.add hb).div_const _
    have hαγ : α ≤ γ := by unfold γ; linarith
    have hγβ : γ ≤ β := by unfold γ; linarith
    have hmid : ∀ᶠ i in l, a i ≤ c i ∧ c i ≤ b i ∧ b i ≤ 1 := by
      filter_upwards [hab] with i hi
      unfold c
      exact ⟨by linarith [hi.1], by linarith [hi.1], hi.2⟩
    rw [pow_succ] at hl
    have hleft := ih ha hc hα hαγ (hγβ.trans hβ)
      (hmid.mono fun _ h => ⟨h.1, h.2.1.trans h.2.2⟩)
      (by unfold γ; linarith only [hl]) (η/2) (half_pos hη)
    have hright := ih hc hb (hα.trans_le hαγ) hγβ hβ
      (hmid.mono fun _ h => h.2) (by unfold γ; linarith only [hl]) (η/2) (half_pos hη)
    have ha0 := hδ.trans hα
    have hc0 := ha0.trans_le hαγ
    have hb0 := ha0.trans_le hαβ
    filter_upwards [hw.eventually (eventually_ge_atTop 1), hmid, hleft, hright]
      with i hi hm h1 h2
    rw [← band_add (rpow_le_rpow_of_exponent_le hi hm.1)
      (rpow_le_rpow_of_exponent_le hi hm.2.1),
      ← intervalIntegral.integral_add_adjacent_intervals
        (test_integrable hδ hF hα.le hαγ (hγβ.trans hβ))
        (test_integrable hδ hF (hα.le.trans hαγ) hγβ hβ),
      add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    rw [log_div hc0.ne' ha0.ne', log_div hb0.ne' hc0.ne', log_div hb0.ne' ha0.ne']
    exact le_of_eq (by ring)

/-- Continuous tests on a moving half-open prime interval. -/
theorem prime_integral_tendsto (hw : Tendsto W l atTop) (hg : ∀ᶠ i in l, Balanced B (W i) (G i))
    (ha : Tendsto a l (𝓝 α)) (hb : Tendsto b l (𝓝 β))
    (hδ : 0 < δ) (hα : δ < α) (hαβ : α ≤ β) (hβ : β ≤ 1)
    (hab : ∀ᶠ i in l, a i ≤ b i ∧ b i ≤ 1) (hF : ContinuousOn F (Set.Icc δ 1)) :
    Tendsto (fun i => ∑ p ∈ band (W i ^ b i) (W i ^ a i), G i p * F (log p / log (W i))) l
      (𝓝 (∫ t in α..β, 2/t * F t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let M := 2 * log (β/α)
  have hm : 0 ≤ M := mul_nonneg (by norm_num) (log_nonneg ((one_le_div (hδ.trans hα)).mpr hαβ))
  let e := ε / (4 * (M + 1))
  have he : 0 < e := by unfold e; positivity
  obtain ⟨r, hr, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hF) e he
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((β-α)/r) (show (1 : ℝ) < 2 by norm_num)
  have heq : e * (4 * (M+1)) = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [split_test hw hg ha hb hδ hα hαβ hβ hab hF hr hclose n
    ((div_lt_iff₀ hr).mp hn) (ε/2) (half_pos hε)] with i hi
  rw [Real.dist_eq]
  refine hi.trans_lt ?_
  change 2 * e * M + ε/2 < ε
  linarith only [heq, he]

/-- The test can depend on the index and on the prime, provided its approximation
is uniform on the moving prime band. -/
theorem prime_integral_uniform_tendsto {U : ι → ℕ → ℝ}
    (hw : Tendsto W l atTop) (hg : ∀ᶠ i in l, Balanced B (W i) (G i))
    (ha : Tendsto a l (𝓝 α)) (hb : Tendsto b l (𝓝 β))
    (hδ : 0 < δ) (hα : δ < α) (hαβ : α ≤ β) (hβ : β ≤ 1)
    (hab : ∀ᶠ i in l, a i ≤ b i ∧ b i ≤ 1) (hF : ContinuousOn F (Set.Icc δ 1))
    (hU : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ p ∈ band (W i ^ b i) (W i ^ a i),
      |U i p - F (log p / log (W i))| ≤ ε) :
    Tendsto (fun i => ∑ p ∈ band (W i ^ b i) (W i ^ a i), G i p * U i p) l
      (𝓝 (∫ t in α..β, 2/t * F t)) := by
  have hlim := prime_integral_tendsto hw hg ha hb hδ hα hαβ hβ hab hF
  have hm := prime_band_tendsto hw hg ha hb (hδ.trans hα) ((hδ.trans hα).trans_le hαβ) hab
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let M := 2 * log (β/α) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos
    (mul_nonneg (by norm_num) (log_nonneg ((one_le_div (hδ.trans hα)).mpr hαβ))) one_pos
  let e := ε/2 / M
  have he : 0 < e := by unfold e; positivity
  filter_upwards [Metric.tendsto_nhds.mp hlim (ε/2) (half_pos hε), hg, hab,
    hw.eventually (eventually_ge_atTop 1), hU e he, hm.eventually (gt_mem_nhds
      (show 2 * log (β/α) < M by unfold M; linarith))] with i hi hgi habi hwi hui hmi
  let P := band (W i ^ b i) (W i ^ a i)
  have herr : |(∑ p ∈ P, G i p * U i p) -
      (∑ p ∈ P, G i p * F (log p / log (W i)))| ≤ ε/2 := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ p ∈ P, G i p * e := by
        refine sum_le_sum fun p hp => ?_
        have hg0 := (hgi.1 p (prime_subset (rpow_le_self_of_one_le hwi habi.2)
          (mem_filter.mp hp).1)).1
        rw [← mul_sub, abs_mul, abs_of_nonneg hg0]
        exact mul_le_mul_of_nonneg_left (hui p hp) hg0
      _ ≤ M * e := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (le_of_lt hmi) he.le
      _ = ε/2 := mul_div_cancel₀ _ hM.ne'
  refine (dist_triangle _ (∑ p ∈ P, G i p * F (log p / log (W i))) _).trans_lt ?_
  rw [Real.dist_eq]
  exact (add_lt_add_of_le_of_lt herr hi).trans_eq (add_halves ε)

end TwoSieve
