import Trial
import QTaylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Block averages of the two-variable trial term. -/

namespace TwoSieve.Trial
open MeasureTheory Finset
noncomputable section
variable (T : Trial) (g : ℕ → ℕ)

def block (i : ℕ) := T.s.filter (fun j => g j = i)
def blockW (i : ℕ) := ∑ j ∈ T.block g i, (T.b j-T.a j)*T.x j
def blockM (i : ℕ) := (∑ j ∈ T.block g i,
  (T.b j-T.a j)*T.x j*((T.a j+T.b j)/2)) / T.blockW g i
def blockInt (i : ℕ) (f : ℝ → ℝ) :=
  ∑ j ∈ T.block g i, ∫ t in T.a j..T.b j, T.x j * f t

lemma blockW_nonneg (i : ℕ) : 0 ≤ T.blockW g i := by
  apply sum_nonneg
  intro j hj
  have h := (mem_filter.mp hj).1
  exact mul_nonneg (sub_nonneg.mpr (T.bounds j h).2.1.le) (T.hx j h).1

private lemma block_moment (i : ℕ) :
    T.blockW g i * T.blockM g i =
      ∑ j ∈ T.block g i, (T.b j-T.a j)*T.x j*((T.a j+T.b j)/2) ∧ T.blockM g i ≤ 1 := by
  have hs : (∑ j ∈ T.block g i, (T.b j-T.a j)*T.x j*((T.a j+T.b j)/2)) ≤ T.blockW g i := by
    refine sum_le_sum fun j hj => ?_
    have h := (mem_filter.mp hj).1
    obtain ⟨_, hab, hb⟩ := T.bounds j h
    exact mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hab.le) (T.hx j h).1)
      (by linarith)
  have h0 : 0 ≤ ∑ j ∈ T.block g i, (T.b j-T.a j)*T.x j*((T.a j+T.b j)/2) := by
    refine sum_nonneg fun j hj => ?_
    have h := (mem_filter.mp hj).1
    obtain ⟨ha, hab, _⟩ := T.bounds j h
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hab.le) (T.hx j h).1)
      (by linarith [T.hδ])
  unfold blockM
  rcases (T.blockW_nonneg g i).eq_or_lt with h | h
  · rw [← h] at hs ⊢
    simp [le_antisymm hs h0]
  · exact ⟨mul_div_cancel₀ _ h.ne', (div_le_one h).mpr hs⟩

private lemma block_affine (i : ℕ) (A D : ℝ) :
    T.blockInt g i (fun t => A + D*(t-T.blockM g i)) = T.blockW g i * A := by
  have he (j : ℕ) : (∫ t in T.a j..T.b j, T.x j * (A + D*(t-T.blockM g i))) =
      (T.b j-T.a j)*T.x j*(A - D*T.blockM g i) +
        (T.b j-T.a j)*T.x j*((T.a j+T.b j)/2)*D := by
    have hi : IntervalIntegrable (fun t : ℝ => t) volume (T.a j) (T.b j) :=
      continuous_id.intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const
        ((hi.sub intervalIntegrable_const).const_mul D), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub hi intervalIntegrable_const, integral_id,
      intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
    ring
  unfold blockInt
  simp_rw [he]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← (T.block_moment g i).1]
  unfold blockW
  ring

private lemma block_affine_le {i : ℕ} {f : ℝ → ℝ} (hf : Continuous f) (A D : ℝ)
    (hle : ∀ j ∈ T.block g i, ∀ t ∈ Set.Icc (T.a j) (T.b j),
      A + D*(t-T.blockM g i) ≤ f t) :
    T.blockW g i * A ≤ T.blockInt g i f := by
  rw [← T.block_affine g i A D]
  unfold blockInt
  refine sum_le_sum fun j hj => ?_
  have h := (mem_filter.mp hj).1
  have hc : Continuous (fun t => T.x j * (A + D*(t-T.blockM g i))) := by fun_prop
  exact intervalIntegral.integral_mono_on (T.bounds j h).2.1.le (hc.intervalIntegrable _ _)
    ((continuous_const.mul hf).intervalIntegrable _ _) fun t ht =>
      mul_le_mul_of_nonneg_left (hle j hj t ht) (T.hx j h).1

variable {μ : Measure ℝ} {c : ℕ → ℝ} {d : ℝ}

/-- A tangent with the quadratic error replaced by its chord over the block.
The affine term vanishes at the weighted mean. -/
private lemma block_tangent (H : Law μ) (i : ℕ)
    (hc : ∀ j ∈ T.s, c (g j) ≤ T.a j ∧ T.b j ≤ c (g j) + d)
    {v : ℝ} (hv : 2 ≤ v) :
    ∃ D : ℝ, ∀ j ∈ T.block g i, ∀ t ∈ Set.Icc (T.a j) (T.b j),
      q μ (v-2*T.blockM g i) - 2*d^2 + D*(t-T.blockM g i) ≤ q μ (v-2*t) := by
  let m := T.blockM g i
  refine ⟨-2 * deriv (q μ) (v-2*m) - 8*(2*c i+d-2*m), ?_⟩
  intro j hj t ht
  obtain ⟨hs, heq⟩ := mem_filter.mp hj
  obtain ⟨hl, hr⟩ := hc j hs
  rw [heq] at hl hr
  have hm : m ≤ 1 := (T.block_moment g i).2
  have ht1 := ht.2.trans (T.bounds j hs).2.2
  have h := (abs_le.mp (H.q_taylor (show 0 ≤ v-2*m by linarith)
    (show 0 ≤ v-2*t by linarith))).1
  have hvar := mul_nonneg (sub_nonneg.mpr (hl.trans ht.1)) (sub_nonneg.mpr (ht.2.trans hr))
  change q μ (v-2*m) - 2*d^2 + _ * (t-m) ≤ _
  linarith only [h, hvar, sq_nonneg (2*c i+d-2*m)]

private lemma block_continuous (i : ℕ) {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    Continuous (fun t => T.blockInt g i (f t)) := by
  unfold blockInt
  refine continuous_finsetSum _ fun j _ => ?_
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t r => T.x j * f t r) (continuous_const.mul hf) _ _

def pairBlock (μ : Measure ℝ) (i j : ℕ) (u : ℝ) :=
  T.blockInt g i (fun t => T.blockInt g j (fun r => q μ (u-2*t-2*r)))

theorem pairBlock_lower (H : Law μ) (i j : ℕ)
    (hc : ∀ k ∈ T.s, c (g k) ≤ T.a k ∧ T.b k ≤ c (g k) + d)
    {u : ℝ} (hu : 4 ≤ u) :
    T.blockW g i * T.blockW g j * (q μ (u-2*T.blockM g i-2*T.blockM g j)-4*d^2) ≤
      T.pairBlock g μ i j u := by
  have hq : Continuous (Function.uncurry fun t r : ℝ => q μ (u-2*t-2*r)) := by
    apply H.q_continuous.comp
    fun_prop
  obtain ⟨D, hD⟩ := T.block_tangent g H i hc
    (show 2 ≤ u-2*T.blockM g j by linarith [(T.block_moment g j).2])
  rw [mul_assoc]
  refine T.block_affine_le g (T.block_continuous g j hq) _ (T.blockW g j * D) ?_
  intro k hk t ht
  have ht1 := ht.2.trans (T.bounds k (mem_filter.mp hk).1).2.2
  obtain ⟨E, hE⟩ := T.block_tangent g H j hc (show 2 ≤ u-2*t by linarith)
  have hqt : Continuous (fun r : ℝ => q μ (u-2*t-2*r)) := H.q_continuous.comp (by fun_prop)
  refine le_trans ?_ (T.block_affine_le g hqt _ E hE)
  rw [show u-2*T.blockM g i-2*T.blockM g j = u-2*T.blockM g j-2*T.blockM g i by ring,
    show u-2*t-2*T.blockM g j = u-2*T.blockM g j-2*t by ring]
  linarith only [mul_le_mul_of_nonneg_left (hD k hk t ht) (T.blockW_nonneg g j)]

lemma pairBlock_continuous (H : Law μ) (i j : ℕ) : Continuous (T.pairBlock g μ i j) := by
  apply T.block_continuous
  have hq : Continuous (Function.uncurry fun x : ℝ × ℝ => fun r : ℝ =>
      q μ (x.1-2*x.2-2*r)) := by
    apply H.q_continuous.comp
    fun_prop
  unfold blockInt
  refine continuous_finsetSum _ fun k _ => ?_
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (x : ℝ × ℝ) r => T.x k * q μ (x.1-2*x.2-2*r)) (continuous_const.mul hq) _ _

private lemma unroll_pair (H : Law μ) (i j : ℕ) (u : ℝ) :
    T.pairBlock g μ i j u = ∑ k ∈ T.block g i, ∑ n ∈ T.block g j,
      ∫ t in T.a k..T.b k, ∫ r in T.a n..T.b n, T.x k * T.x n * q μ (u-2*t-2*r) := by
  unfold pairBlock blockInt
  refine sum_congr rfl fun k _ => ?_
  have hi (n : ℕ) (_ : n ∈ T.block g j) :
      IntervalIntegrable (fun t => T.x k * ∫ r in T.a n..T.b n,
        T.x n * q μ (u-2*t-2*r)) volume (T.a k) (T.b k) := by
    have hc : Continuous (Function.uncurry fun t r : ℝ => T.x n * q μ (u-2*t-2*r)) := by
      refine continuous_const.mul (H.q_continuous.comp ?_)
      fun_prop
    have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hc (T.a n) (T.b n)
    exact (hi.intervalIntegrable _ _).const_mul _
  simp_rw [mul_sum]
  rw [intervalIntegral.integral_finsetSum hi]
  refine sum_congr rfl fun n _ => ?_
  simp_rw [mul_assoc (T.x k) (T.x n), intervalIntegral.integral_const_mul]

theorem K_blocks (H : Law μ) {S : Finset ℕ} (hg : ∀ j ∈ T.s, g j ∈ S) (u : ℝ) :
    T.K μ u = ∑ i ∈ S, ∑ j ∈ S, T.pairBlock g μ i j u := by
  unfold K
  rw [← sum_fiberwise_of_maps_to hg]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [T.unroll_pair g H]
  rw [sum_comm (s := S) (t := T.block g i)]
  refine sum_congr rfl fun k _ => ?_
  exact (sum_fiberwise_of_maps_to hg _).symm

private theorem cubic_integral (a b c e f j : ℝ) :
    (∫ x in a..b, c + e*x + f*x^2 + j*x^3) = c*(b-a) + e*(b^2-a^2)/2 +
      f*(b^3-a^3)/3 + j*(b^4-a^4)/4 := by
  have he : IntervalIntegrable (fun x => e*x) volume a b :=
    (by fun_prop : Continuous (fun x => e*x)).intervalIntegrable _ _
  have hf : IntervalIntegrable (fun x => f*x^2) volume a b :=
    (by fun_prop : Continuous (fun x => f*x^2)).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun x => j*x^3) volume a b :=
    (by fun_prop : Continuous (fun x => j*x^3)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ((intervalIntegrable_const.add he).add hf) hj,
    intervalIntegral.integral_add (intervalIntegrable_const.add he) hf,
    intervalIntegral.integral_add intervalIntegrable_const he, intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow, integral_pow]
  ring

private theorem weighted_quadratic (b h Q D : ℝ) :
    (∫ u in b..(b+h), 2*(u+1)*(Q + D*(u-(b+h/2)) - 2*(u-(b+h/2))^2)) =
      ((b+h+1)^2-(b+1)^2)*(Q - h^2/6) + D*h^3/6 := by
  let m := b+h/2
  have he (u : ℝ) : 2*(u+1)*(Q + D*(u-(b+h/2)) - 2*(u-(b+h/2))^2) =
      2*(Q-D*m-2*m^2) + 2*(Q-D*m-2*m^2+D+4*m)*u + 2*(D+4*m-2)*u^2 + (-4)*u^3 := by
    unfold m
    ring
  simp_rw [he]
  rw [cubic_integral]
  unfold m
  ring

variable {b h : ℝ}

/-- A single ordered block pair. The linear Taylor term contributes a nonnegative
`q' * h^3 / 6` after weighting by `2*(u+1)`. -/
theorem pairBlock_integral (H : Law μ) (i j : ℕ)
    (hc : ∀ k ∈ T.s, c (g k) ≤ T.a k ∧ T.b k ≤ c (g k) + d)
    (hb : 4 ≤ b) (hh : 0 < h) :
    ((b+h+1)^2-(b+1)^2) * (T.blockW g i * T.blockW g j *
      (q μ (b+h/2-2*T.blockM g i-2*T.blockM g j) - h^2/6 - 4*d^2)) ≤
    ∫ u in b..(b+h), 2*(u+1)*T.pairBlock g μ i j u := by
  let v := b+h/2-2*T.blockM g i-2*T.blockM g j
  let D := deriv (q μ) v
  let Q := q μ v - 4*d^2
  let W := T.blockW g i * T.blockW g j
  have hW : 0 ≤ W := mul_nonneg (T.blockW_nonneg g i) (T.blockW_nonneg g j)
  have hpos : 0 < v := by unfold v; linarith [(T.block_moment g i).2, (T.block_moment g j).2]
  have hD : 0 ≤ D := (H.q_slope hpos).1
  have hc₁ : Continuous (fun u : ℝ =>
      W * (2*(u+1)*(Q + D*(u-(b+h/2)) - 2*(u-(b+h/2))^2))) := by fun_prop
  have hc₂ : Continuous (fun u => 2*(u+1)*T.pairBlock g μ i j u) :=
    (by fun_prop : Continuous (fun u : ℝ => 2*(u+1))).mul (T.pairBlock_continuous g H i j)
  refine le_trans ?_ (intervalIntegral.integral_mono_on (show b ≤ b+h by linarith)
    (hc₁.intervalIntegrable _ _) (hc₂.intervalIntegrable _ _) ?_)
  · rw [intervalIntegral.integral_const_mul, weighted_quadratic]
    change _ * (W * (q μ v - _ - _)) ≤ _
    unfold Q
    linarith only [mul_nonneg hW (mul_nonneg hD (pow_nonneg hh.le 3))]
  · intro u hu
    have hu' := hb.trans hu.1
    have harg : 0 ≤ u-2*T.blockM g i-2*T.blockM g j := by
      linarith [(T.block_moment g i).2, (T.block_moment g j).2]
    have ht := (abs_le.mp (H.q_taylor hpos.le harg)).1
    rw [show u-2*T.blockM g i-2*T.blockM g j - v = u-(b+h/2) by unfold v; ring] at ht
    rw [mul_left_comm W]
    refine mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left ?_ hW)
      (T.pairBlock_lower g H i j hc hu')) (by linarith)
    unfold Q D
    linarith only [ht]

/-- The block-width error is independent of the number and sizes of the trial cells. -/
theorem K_block_lower (H : Law μ) {S : Finset ℕ} (hg : ∀ j ∈ T.s, g j ∈ S)
    (hc : ∀ j ∈ T.s, c (g j) ≤ T.a j ∧ T.b j ≤ c (g j) + d)
    (hb : 4 ≤ b) (hh : 0 < h) :
    ((b+h+1)^2-(b+1)^2) * (∑ i ∈ S, ∑ j ∈ S, T.blockW g i * T.blockW g j *
      (q μ (b+h/2-2*T.blockM g i-2*T.blockM g j) - h^2/6 - 4*d^2)) ≤
    ∫ u in b..(b+h), 2*(u+1)*T.K μ u := by
  have hi (i j : ℕ) : IntervalIntegrable
      (fun u => 2*(u+1)*T.pairBlock g μ i j u) volume b (b+h) :=
    (Continuous.mul (by fun_prop) (T.pairBlock_continuous g H i j)).intervalIntegrable _ _
  have hj (i : ℕ) (_ : i ∈ S) : IntervalIntegrable
      (fun u => ∑ j ∈ S, 2*(u+1)*T.pairBlock g μ i j u) volume b (b+h) := by
    rw [show (fun u => ∑ j ∈ S, 2*(u+1)*T.pairBlock g μ i j u) =
      ∑ j ∈ S, fun u => 2*(u+1)*T.pairBlock g μ i j u by ext u; simp]
    exact IntervalIntegrable.sum S (fun j _ => hi i j)
  simp_rw [T.K_blocks g H hg, mul_sum]
  rw [intervalIntegral.integral_finsetSum hj]
  refine sum_le_sum fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun j _ => hi i j)]
  exact sum_le_sum fun j _ => T.pairBlock_integral g H i j hc hb hh

end
end TwoSieve.Trial
