import Trial
import ProductPrime
import MomentError

namespace TwoSieve.Trial
open Real Finset MeasureTheory Filter Strict
open scoped Topology

variable (T : Trial) {B : ℝ} {μ : Measure ℝ}

private theorem intervals (j : ℕ) (hj : j ∈ T.s) :
    0 < T.a j ∧ T.a j ≤ T.b j ∧ T.b j ≤ 1 := by
  obtain ⟨ha, hab, hb⟩ := T.bounds j hj
  exact ⟨T.hδ.trans_le ha, hab.le, hb⟩

theorem g_limit : Tendsto (fun d : Input B => ∑ p ∈ T.P d.z, d.g p)
    (Input.large B) (𝓝 T.G) := by
  have h : Tendsto (fun d : Input B => ∑ j ∈ T.s,
      ∑ p ∈ band (d.z^T.b j) (d.z^T.a j), d.g p) (Input.large B) (𝓝 T.G) := by
    refine tendsto_finsetSum T.s fun j hj => ?_
    obtain ⟨ha,hab,hb⟩ := T.intervals j hj
    exact prime_band_tendsto Input.tendsto_z (Eventually.of_forall Input.hg)
      tendsto_const_nhds tendsto_const_nhds ha (ha.trans_le hab)
      (Eventually.of_forall fun _ => ⟨hab,hb⟩)
  refine h.congr' ?_
  filter_upwards [Input.tendsto_z.eventually (eventually_gt_atTop 1)] with d hd
  exact (sum_biUnion (disjoint_prime_bands T.s T.a T.b T.disj hd)).symm

/-- A factor of `loc` absorbs the denominator of the prime intensity on each band. -/
private theorem test_limit (F : ℝ → ℝ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ j ∈ T.s, ContinuousOn (f j) (Set.Icc (T.a j) (T.b j)))
    (he : ∀ j ∈ T.s, ∀ t ∈ Set.Ico (T.a j) (T.b j), F t = t * f j t) :
    Tendsto (fun d : Input B => ∑ p ∈ T.P d.z, d.g p * F (loc d.z p))
      (Input.large B) (𝓝 (2 * ∑ j ∈ T.s, ∫ t in T.a j..T.b j, f j t)) := by
  rw [mul_sum]
  have h : Tendsto (fun d : Input B => ∑ j ∈ T.s, ∑ p ∈ band (d.z^T.b j) (d.z^T.a j),
      d.g p * F (loc d.z p)) (Input.large B)
      (𝓝 (∑ j ∈ T.s, 2 * ∫ t in T.a j..T.b j, f j t)) := by
    refine tendsto_finsetSum T.s fun j hj => ?_
    obtain ⟨ha,hab,hb⟩ := T.intervals j hj
    let clamp := fun t : ℝ => max (T.a j) (min (T.b j) t)
    have hclamp (t : ℝ) : clamp t ∈ Set.Icc (T.a j) (T.b j) :=
      ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
    have hfix (t : ℝ) (ht : t ∈ Set.Icc (T.a j) (T.b j)) : clamp t = t := by
      simp only [clamp, min_eq_right ht.2, max_eq_right ht.1]
    have hcont : Continuous (fun t => t * f j (clamp t)) :=
      continuous_id.mul ((hf j hj).comp_continuous (by unfold clamp; fun_prop) hclamp)
    have heq : 2 * (∫ t in T.a j..T.b j, f j t) =
        ∫ t in T.a j..T.b j, 2/t * (t * f j (clamp t)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr ?_
      rw [Set.uIcc_of_le hab]
      intro t ht
      have ht0 := ha.trans_le ht.1
      dsimp only
      rw [hfix t ht]
      field_simp
    rw [heq]
    refine (prime_integral_tendsto (G := Input.g) Input.tendsto_z
      (Eventually.of_forall Input.hg) tendsto_const_nhds tendsto_const_nhds
      (half_pos ha) (half_lt_self ha) hab hb (Eventually.of_forall fun _ => ⟨hab,hb⟩)
      hcont.continuousOn).congr' ?_
    filter_upwards [Input.tendsto_z.eventually (eventually_gt_atTop 1)] with d hd
    refine sum_congr rfl fun p hp => ?_
    have ht := log_ratio_mem_band hd hp
    rw [loc, he j hj _ ht, hfix _ (Set.Ico_subset_Icc_self ht)]
  refine h.congr' ?_
  filter_upwards [Input.tendsto_z.eventually (eventually_gt_atTop 1)] with d hd
  exact (sum_biUnion (disjoint_prime_bands T.s T.a T.b T.disj hd)).symm

theorem phi_limit : Tendsto (fun d : Input B => ∑ p ∈ T.P d.z, d.g p * T.φ d.z p)
    (Input.large B) (𝓝 (2*T.D)) := by
  have h := T.test_limit (B := B) (fun t => t * T.value t) (fun j _ => T.x j)
    (fun _ _ => continuousOn_const) (fun _ hj _ ht => by rw [T.value_eq hj ht])
  simpa only [D, φ, intervalIntegral.integral_const, smul_eq_mul] using h

theorem cost_limit {L : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hL : ∀ j ∈ T.s, ContinuousOn (L j) (Set.Icc (T.a j) (T.b j)))
    (hpos : ∀ j ∈ T.s, ∀ t ∈ Set.Icc (T.a j) (T.b j), 0 < L j t)
    (heq : ∀ j ∈ T.s, ∀ t ∈ Set.Ico (T.a j) (T.b j), f t = L j t) :
    Tendsto (fun d : Input B => ∑ p ∈ T.P d.z, d.g p * T.φ d.z p ^ 2 / f (loc d.z p))
      (Input.large B) (𝓝 (2*T.cost L)) := by
  simp_rw [mul_div_assoc]
  refine T.test_limit (fun t => (t*T.value t)^2/f t) (fun j t => t*T.x j^2/L j t)
    (fun j hj => (continuousOn_id.mul continuousOn_const).div (hL j hj)
      (fun t ht => (hpos j hj t ht).ne')) ?_
  intro j hj t ht
  rw [T.value_eq hj ht, heq j hj t ht]
  ring

private theorem pair_limit (hμ : Law μ) (u : ℝ) :
    Tendsto (fun d : Input B => pairPrimeSum μ d.z u d.g (T.P d.z) (T.φ d.z))
      (Input.large B) (𝓝 (4*T.K μ u)) := by
  let H := fun t r : ℝ => t*T.value t * (r*T.value r) * q μ (u-2*t-2*r)
  let F := fun (j k : ℕ) (t r : ℝ) => t*T.x j * (r*T.x k) * q μ (u-2*t-2*r)
  have hc (j : ℕ) (_ : j ∈ T.s) (k : ℕ) (_ : k ∈ T.s) : Continuous (Function.uncurry (F j k)) := by
    have hq := hμ.q_continuous
    unfold F Function.uncurry
    fun_prop
  have he (j : ℕ) (hj : j ∈ T.s) (k : ℕ) (hk : k ∈ T.s) :
      ∀ t ∈ Set.Ico (T.a j) (T.b j), ∀ r ∈ Set.Ico (T.a k) (T.b k), H t r = F j k t r := by
    intro t ht r hr
    simp only [H, F, T.value_eq hj ht, T.value_eq hk hr]
  have h := product_prime_biUnion_tendsto (G := Input.g) (Input.tendsto_z (B := B))
    (Eventually.of_forall Input.hg) T.s T.s T.a T.b T.a T.b T.intervals T.intervals
    T.disj T.disj H F hc he
  suffices hv : (∑ j ∈ T.s, ∑ k ∈ T.s, ∫ t in T.a j..T.b j,
      2/t * ∫ r in T.a k..T.b k, 2/r * F j k t r) = 4*T.K μ u by
    rw [← hv]
    exact h
  unfold K
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨ha,hab,_⟩ := T.intervals j hj
  obtain ⟨hc',hcd,_⟩ := T.intervals k hk
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr ?_
  rw [Set.uIcc_of_le hab]
  intro t ht
  have ht0 := ha.trans_le ht.1
  dsimp only
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr ?_
  rw [Set.uIcc_of_le hcd]
  intro r hr
  have hr0 := hc'.trans_le hr.1
  dsimp only [F]
  field_simp
  ring

theorem moment_limit (hμ : Law μ) (hB : 2 ≤ B) (u : ℝ) :
    Tendsto (fun d : Input B => dualMoment d.z u d.g (T.P d.z) (T.φ d.z) 1)
      (Input.large B) (𝓝 (2*T.Pq μ u)) ∧
    Tendsto (fun d : Input B => dualMoment d.z u d.g (T.P d.z) (T.φ d.z) 2)
      (Input.large B) (𝓝 (2*T.J μ u + 4*T.K μ u)) := by
  refine hμ.dual_moment_limit hB T.hδ u T.P T.φ (fun _ => T.subset)
    (fun _ => T.large) (fun _ => T.phi_bounds) T.g_limit ?_ ?_ (T.pair_limit hμ u)
  · refine T.test_limit (fun t => (t*T.value t)^1 * q μ (u-2*t))
      (fun j t => T.x j * q μ (u-2*t)) ?_ ?_
    · intro j _
      have hq := hμ.q_continuous
      fun_prop
    · intro j hj t ht
      rw [T.value_eq hj ht]
      ring
  · refine T.test_limit (fun t => (t*T.value t)^2 * q μ (u-2*t))
      (fun j t => t*T.x j^2 * q μ (u-2*t)) ?_ ?_
    · intro j _
      have hq := hμ.q_continuous
      fun_prop
    · intro j hj t ht
      rw [T.value_eq hj ht]
      ring

end TwoSieve.Trial
