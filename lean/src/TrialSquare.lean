import QTaylor
import Dual
import Four

namespace TwoSieve
open Real Finset MeasureTheory

theorem midpoint_majorant {a b v m k : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hi : IntervalIntegrable f volume a b)
    (hf : ∀ x ∈ Set.Icc a b, f x ≤ v + m*(x-(a+b)/2) + k*(x-(a+b)/2)^2) :
    (∫ x in a..b, f x) ≤ (b-a)*(v + k*(b-a)^2/12) := by
  let c := (a+b)/2
  let F := fun x : ℝ => v*x + m/2*(x-c)^2 + k/3*(x-c)^3
  let G := fun x : ℝ => v + m*(x-c) + k*(x-c)^2
  have hd (x : ℝ) : HasDerivAt F (G x) x := by
    have hx := (hasDerivAt_id' x).sub_const c
    convert (((hasDerivAt_id' x).const_mul v).add ((hx.pow 2).const_mul (m/2))).add
      ((hx.pow 3).const_mul (k/3)) using 1
    unfold G
    ring
  have hg := (by unfold G; fun_prop : Continuous G).intervalIntegrable (μ := volume) a b
  refine (intervalIntegral.integral_mono_on hab hi hg hf).trans_eq ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hg]
  unfold F c
  ring

namespace Trial
variable (T : Trial) {μ : Measure ℝ} {u v b h : ℝ}

theorem Pq_midpoint (hm : Law μ) (hu : 4 ≤ u) :
    T.Pq μ u ≤ ∑ j ∈ T.s, (T.b j-T.a j)*T.x j*
      (q μ (u - (T.a j+T.b j)) + (T.b j-T.a j)^2) := by
  refine sum_le_sum fun j hj => ?_
  obtain ⟨_,hab,hb⟩ := T.bounds j hj
  have hx := (T.hx j hj).1
  have hq := hm.q_continuous
  have hi : IntervalIntegrable (fun t => T.x j * q μ (u-2*t)) volume (T.a j) (T.b j) :=
    (by fun_prop : Continuous (fun t => T.x j * q μ (u-2*t))).intervalIntegrable _ _
  let y := u - (T.a j + T.b j)
  refine le_trans (midpoint_majorant (v := T.x j * q μ y)
    (m := -2*T.x j*deriv (q μ) y) (k := 8*T.x j) hab.le hi ?_) ?_
  · intro t ht
    have hh := (abs_le.mp (hm.q_taylor (by unfold y; linarith : 0 ≤ y)
      (by linarith [ht.2] : 0 ≤ u-2*t))).2
    unfold y at hh ⊢
    linarith only [mul_le_mul_of_nonneg_left hh hx]
  · unfold y
    linarith only [mul_nonneg (sub_nonneg.mpr hab.le) (mul_nonneg hx (sq_nonneg (T.b j-T.a j)))]

private noncomputable def avg (f : ℝ → ℝ) :=
  ∑ j ∈ T.s, ∫ t in T.a j..T.b j, T.x j * f t

private theorem avg_bound {f : ℝ → ℝ} {M : ℝ} (hD : T.D ≤ 1/40) (hM : 0 ≤ M)
    (hf : ∀ t ≤ 1, |f t| ≤ M) : |T.avg f| ≤ M/40 := by
  refine le_trans (b := T.D*M) ?_ (by linarith only [mul_le_mul_of_nonneg_right hD hM])
  rw [avg, D, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  obtain ⟨_,hab,hb⟩ := T.bounds j hj
  rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg (T.hx j hj).1]
  have h : ‖∫ t in T.a j..T.b j, f t‖ ≤ M * |T.b j-T.a j| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le hab.le] at ht
    rw [norm_eq_abs]
    exact hf t (ht.2.trans hb)
  rw [norm_eq_abs, abs_of_pos (sub_pos.mpr hab)] at h
  exact (mul_le_mul_of_nonneg_left h (T.hx j hj).1).trans_eq (by ring)

private theorem avg_sub {f g : ℝ → ℝ} (hf : ContinuousOn f (Set.Iic 1))
    (hg : ContinuousOn g (Set.Iic 1)) :
    T.avg (fun t => f t - g t) = T.avg f - T.avg g := by
  unfold avg
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨_, hab, hb⟩ := T.bounds j hj
  have hs : Set.uIcc (T.a j) (T.b j) ⊆ Set.Iic (1 : ℝ) := by
    rw [Set.uIcc_of_le hab.le]
    exact fun _ h => h.2.trans hb
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((hf.mono hs).intervalIntegrable) ((hg.mono hs).intervalIntegrable),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_sub]

private theorem avg_mul (f : ℝ → ℝ) (c : ℝ) :
    T.avg (fun t => f t * c) = T.avg f * c := by
  unfold avg
  rw [sum_mul]
  exact sum_congr rfl fun _ _ => by simp only [← mul_assoc, intervalIntegral.integral_mul_const]

private noncomputable def numerator (μ : Measure ℝ) (u : ℝ) := 1 + 2*T.Pq μ u

private noncomputable def linear (μ : Measure ℝ) (u : ℝ) :=
  2 * T.avg (fun t => deriv (q μ) (u-2*t))

private theorem numerator_estimates (hm : Law μ) (hD : T.D ≤ 1/40)
    (hu : 4 ≤ u) (hv : 4 ≤ v) :
    |T.numerator μ u| ≤ 23/10 ∧ |T.linear μ u| ≤ 11/20 ∧
    |T.numerator μ v - T.numerator μ u| ≤ 11/20*|v-u| ∧
    |T.numerator μ v - T.numerator μ u - T.linear μ u*(v-u)| ≤ 1/10*(v-u)^2 := by
  let f := fun a t : ℝ => q μ (a-2*t)
  let g := fun t : ℝ => deriv (q μ) (u-2*t)
  have hf (a : ℝ) : ContinuousOn (f a) (Set.Iic 1) :=
    (hm.q_continuous.comp (by fun_prop : Continuous (fun t : ℝ => a-2*t))).continuousOn
  have hg : ContinuousOn g (Set.Iic 1) := by
    have hcont : ContinuousOn (deriv (q μ)) (Set.Ioi 0) :=
      fun _ ht => (hm.q_second_deriv ht).continuousAt.continuousWithinAt
    exact hcont.comp (f := fun t => u-2*t) (by fun_prop)
      (fun t ht => show 0 < u-2*t by linarith [show t ≤ 1 from ht])
  have h₀ := T.avg_bound (f := f u) hD (by norm_num : (0 : ℝ) ≤ 26) fun t _ =>
    (abs_of_nonneg (q_nonneg _ _)).le.trans ((hm.q_le_A _).trans A_lt_26.le)
  have h₁ := T.avg_bound (f := g) hD (by norm_num : (0 : ℝ) ≤ 11)
    (fun t _ => hm.q_deriv_bound _)
  have h₂ := T.avg_bound (f := fun t => f v t - f u t) hD
    (by positivity : 0 ≤ 11*|v-u|) fun t _ => by
      have h := hm.q_lipschitz (u-2*t) (v-2*t)
      rw [sub_sub_sub_cancel_right] at h
      exact h
  have h₃ := T.avg_bound (f := fun t => (f v t - f u t) - g t*(v-u)) hD
    (by positivity : 0 ≤ 2*(v-u)^2) fun t ht => by
      have h := hm.q_taylor (by linarith : 0 ≤ u-2*t) (by linarith : 0 ≤ v-2*t)
      rw [sub_sub_sub_cancel_right] at h
      exact h
  rw [T.avg_sub (hf v) (hf u)] at h₂
  rw [T.avg_sub (f := fun t => f v t - f u t) (g := fun t => g t*(v-u))
    ((hf v).sub (hf u)) (hg.mul continuousOn_const), T.avg_sub (hf v) (hf u), T.avg_mul] at h₃
  change |1+2*T.avg (f u)| ≤ _ ∧ |2*T.avg g| ≤ _ ∧
    |1+2*T.avg (f v) - (1+2*T.avg (f u))| ≤ _ ∧
    |1+2*T.avg (f v) - (1+2*T.avg (f u)) - 2*T.avg g*(v-u)| ≤ _
  simp only [abs_le] at h₀ h₁ h₂ h₃ ⊢
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem ratio_estimate {B B' N Q Q' R d : ℝ}
    (hQ : 13 ≤ Q) (hR : 13 ≤ R) (hB : |B| ≤ 23/10)
    (hB' : |B'| ≤ 11/20) (hQ' : |Q'| ≤ 11)
    (hN : |N-B| ≤ 11/20*|d|) (hR' : |R-Q| ≤ 11*|d|)
    (hNT : |N-B-B'*d| ≤ 1/10*d^2) (hRT : |R-Q-Q'*d| ≤ 2*d^2) :
    let r := B/Q
    let m := 2*r*B' - r^2*Q'
    |m| ≤ 3/5 ∧ N^2/R ≤ B^2/Q + m*d + 3/5*d^2 := by
  intro r m
  have hq : 0 < Q := by linarith
  have hr : 0 < R := by linarith
  have hrad : |r| ≤ 9/50 := by
    rw [show r = B/Q from rfl, abs_div, abs_of_pos hq, div_le_iff₀ hq]
    linarith only [hB, hQ]
  have hr2 : |r^2| ≤ (9/50)^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hrad _
  have h2r : |2*r| ≤ 2*(9/50) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hrad (by norm_num)
  constructor
  · unfold m
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (2*r) B', abs_mul (r^2) Q']
    linarith only [mul_le_mul h2r hB' (abs_nonneg _) (by norm_num),
      mul_le_mul hr2 hQ' (abs_nonneg _) (by norm_num)]
  have hdiff : |N-r*R| ≤ 253/100*|d| := by
    have he : N-r*R = (N-B) - r*(R-Q) := by
      unfold r
      field_simp
      ring
    rw [he]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    linarith only [hN, mul_le_mul hrad hR' (abs_nonneg _) (by norm_num)]
  have hsq : (N-r*R)^2/R ≤ (253/100)^2*d^2/13 := by
    refine div_le_div₀ (by positivity) ?_ (by norm_num) hR
    have hs := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    rwa [sq_abs, mul_pow, sq_abs] at hs
  have h₁ : 2*r*(N-B-B'*d) ≤ 2*(9/50)*(1/10*d^2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul h2r hNT (abs_nonneg _) (by norm_num)
  have h₂ : -(r^2*(R-Q-Q'*d)) ≤ (9/50)^2*(2*d^2) := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hr2 hRT (abs_nonneg _) (by norm_num)
  have hid : N^2/R = B^2/Q + m*d + 2*r*(N-B-B'*d) - r^2*(R-Q-Q'*d) + (N-r*R)^2/R := by
    unfold m r
    field_simp
    ring
  rw [hid]
  linarith only [h₁,h₂,hsq,sq_nonneg d]

theorem Pq_continuous (hm : Law μ) : Continuous (T.Pq μ) := by
  unfold Pq
  refine continuous_finsetSum _ fun j _ => ?_
  have hq := hm.q_continuous
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun u t : ℝ => T.x j * q μ (u-2*t)) (by unfold Function.uncurry; fun_prop) _ _

theorem square_continuous (hm : Law μ) : ContinuousOn (T.square μ) (Set.Ici 4) := by
  have hp := T.Pq_continuous hm
  exact ((continuous_const.add (continuous_const.mul hp)).pow 2).continuousOn.div
    hm.q_continuous.continuousOn (fun v hv => (hm.q_pos (by linarith [show 4 ≤ v from hv])).ne')

private theorem square_upper (hm : Law μ) (hD : T.D ≤ 1/40) (hu : 4 ≤ u) :
    ∃ m : ℝ, |m| ≤ 3/5 ∧ ∀ v ≥ 4, T.square μ v ≤ T.square μ u + m*(v-u) + 3/5*(v-u)^2 := by
  have hq {v : ℝ} (hv : 4 ≤ v) : 13 ≤ q μ v := hm.q_four.le.trans (hm.q_mono hv)
  have he (v : ℝ) (hv : 4 ≤ v) := by
    obtain ⟨h₀,h₁,h₂,h₃⟩ := T.numerator_estimates hm hD hu hv
    exact ratio_estimate (hq hu) (hq hv) h₀ h₁ (hm.q_deriv_bound u) h₂ (hm.q_lipschitz u v)
      h₃ (hm.q_taylor (by linarith) (by linarith))
  exact ⟨_, (he u hu).1, fun v hv => (he v hv).2⟩

theorem square_midpoint (hm : Law μ) (hD : T.D ≤ 1/40) (hb : 4 ≤ b) (hh : 0 < h)
    (hh9 : b+h ≤ 9) :
    (∫ v in b..b+h, 2*(v+1)*T.square μ v) ≤
      ((b+h+1)^2-(b+1)^2)*(T.square μ (b+h/2) + h^2/12) := by
  let c := b+h/2
  have hc : 4 ≤ c := by unfold c; linarith
  obtain ⟨m, hm', major⟩ := T.square_upper hm hD hc
  have hab : b ≤ b+h := by linarith
  have hi : IntervalIntegrable (fun v => 2*(v+1)*T.square μ v) volume b (b+h) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact (by fun_prop : ContinuousOn (fun v : ℝ => 2*(v+1)) (Set.Icc b (b+h))).mul
      ((T.square_continuous hm).mono fun _ hv => hb.trans hv.1)
  refine le_trans (midpoint_majorant (v := 2*(c+1)*T.square μ c)
    (m := 2*((c+1)*m + T.square μ c)) (k := 2*(c+1)) hab hi ?_) ?_
  · intro v hv
    rw [show (b+(b+h))/2 = c by unfold c; ring]
    have hv4 := hb.trans hv.1
    have hw : m + 3/5*(v+1) ≤ c+1 := by
      unfold c
      linarith only [(abs_le.mp hm').2, hb, hh9, hv.2]
    linarith only [mul_le_mul_of_nonneg_left (major v hv4) (show 0 ≤ 2*(v+1) by linarith),
      mul_le_mul_of_nonneg_right hw (sq_nonneg (v-c))]
  · unfold c
    exact le_of_eq (by ring)

end Trial
end TwoSieve
