import Trial
import QTaylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace TwoSieve
open Finset Real MeasureTheory

lemma quadratic_mean (a h c d e : ℝ) :
    (∫ x in a..a+h, c + d*(x-(a+h/2)) + e*(x-(a+h/2))^2) =
      h*(c + e*h^2/12) := by
  let m := a+h/2
  have he (x : ℝ) : c + d*(x-(a+h/2)) + e*(x-(a+h/2))^2 =
      (c-d*m+e*m^2) + (d-2*e*m)*x + e*x^2 := by unfold m; ring
  have hx : IntervalIntegrable (fun x : ℝ => (d-2*e*m)*x) volume a (a+h) :=
    (by fun_prop : Continuous (fun x : ℝ => (d-2*e*m)*x)).intervalIntegrable _ _
  have hy : IntervalIntegrable (fun x : ℝ => e*x^2) volume a (a+h) :=
    (by fun_prop : Continuous (fun x : ℝ => e*x^2)).intervalIntegrable _ _
  simp_rw [he]
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add hx) hy,
    intervalIntegral.integral_add intervalIntegrable_const hx, intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow]
  unfold m
  ring

lemma weighted_quadratic_mean (a h c d e : ℝ) :
    (∫ x in a..a+h, 2*(x+1)*(c + d*(x-(a+h/2)) + e*(x-(a+h/2))^2)) =
      ((a+h+1)^2-(a+1)^2)*(c + e*h^2/12) + d*h^3/6 := by
  let m := a+h/2
  let F := fun x : ℝ =>
    2*(m+1)*(c*(x-m)+d*(x-m)^2/2+e*(x-m)^3/3) +
    2*(c*(x-m)^2/2+d*(x-m)^3/3+e*(x-m)^4/4)
  have hd (x : ℝ) : HasDerivAt F (2*(x+1)*(c + d*(x-(a+h/2)) + e*(x-(a+h/2))^2)) x := by
    have hx := (hasDerivAt_id' x).sub_const m
    have pow (n : ℕ) (p : ℝ) := (((hx.pow n).const_mul p).div_const (n:ℝ))
    convert (((((hx.const_mul c).add (pow 2 d)).add (pow 3 e)).const_mul (2*(m+1))).add
      ((((pow 2 c).add (pow 3 d)).add (pow 4 e)).const_mul 2)) using 1
    norm_num
    unfold m
    ring
  have hc : Continuous (fun x : ℝ => 2*(x+1)*(c + d*(x-(a+h/2)) + e*(x-(a+h/2))^2)) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
  unfold F m
  ring

variable {μ : Measure ℝ} {a b h : ℝ}

private lemma diagonal_inner (hm : Law μ) (ha : 0 ≤ a) (ha' : a+h ≤ 1)
    (hb : 4 ≤ b) (hh : 0 < h) {u : ℝ} (hu : u ∈ Set.Icc b (b+h)) :
    let m := a+h/2
    let c := b+h/2
    let d := deriv (q μ) (c-2*m)
    h*(m*q μ (c-2*m) - (2*d+8)*h^2/12 + (m*d)*(u-c) + (-2)*(u-c)^2) ≤
      ∫ t in a..a+h, t*q μ (u-2*t) := by
  intro m c d
  let Q := q μ (c-2*m)
  let C := m*Q + m*d*(u-c) - 2*(u-c)^2
  let D := Q + d*(u-c) - 2*m*d + 8*(u-c)
  let E := -(2*d+8)
  have hx : 0 ≤ c-2*m := by unfold c m; linarith
  have hq := hm.q_continuous
  have hc : Continuous (fun t : ℝ => C+D*(t-m)+E*(t-m)^2) := by fun_prop
  have hc' : Continuous (fun t : ℝ => t*q μ (u-2*t)) := by fun_prop
  have hs := intervalIntegral.integral_mono_on (μ := volume) (show a ≤ a+h by linarith)
    (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _) (fun t ht => by
      have h0 := ha.trans ht.1
      have h1 := ht.2.trans ha'
      have hq' := hm.q_taylor hx (show 0 ≤ u-2*t by linarith [hu.1])
      have hmul := mul_le_mul_of_nonneg_left (abs_le.mp hq').1 h0
      have hs' := mul_le_of_le_one_left (sq_nonneg (u-2*t-(c-2*m))) h1
      unfold C D E Q d
      linarith only [hmul,hs'])
  rw [show (∫ t in a..a+h, C+D*(t-m)+E*(t-m)^2) = h*(C+E*h^2/12)
    from quadratic_mean a h C D E] at hs
  unfold C E Q at hs
  linarith only [hs]

theorem Law.diagonal_cell (hm : Law μ) (ha : 0 ≤ a) (ha' : a+h ≤ 1)
    (hb : 4 ≤ b) (hh : 0 < h) :
    ((b+h+1)^2-(b+1)^2)*h*((a+h/2)*q μ (b+h/2-2*(a+h/2))-3*h^2) ≤
      ∫ u in b..b+h, 2*(u+1)*(∫ t in a..a+h, t*q μ (u-2*t)) := by
  let m := a+h/2
  let c := b+h/2
  let d := deriv (q μ) (c-2*m)
  let Q := q μ (c-2*m)
  let C := m*Q - (2*d+8)*h^2/12
  have hx : 0 < c-2*m := by unfold c m; linarith
  have hd : 0 ≤ d := (hm.q_slope hx).1
  have hd' : d ≤ 11 := (le_abs_self _).trans (hm.q_deriv_bound _)
  have hm0 : 0 ≤ m := by unfold m; positivity
  have hv : 0 ≤ (b+h+1)^2-(b+1)^2 := by nlinarith
  have hq := hm.q_continuous
  have hi : Continuous (fun u : ℝ => ∫ t in a..a+h, t*q μ (u-2*t)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    fun_prop
  have hc : Continuous (fun u : ℝ => 2*(u+1)*(h*(C+(m*d)*(u-c)+(-2)*(u-c)^2))) := by
    fun_prop
  have hc' : Continuous (fun u : ℝ => 2*(u+1)*(∫ t in a..a+h, t*q μ (u-2*t))) :=
    (continuous_const.mul (continuous_id.add continuous_const)).mul hi
  refine le_trans ?_ (intervalIntegral.integral_mono_on (show b ≤ b+h by linarith)
    (hc.intervalIntegrable _ _) (hc'.intervalIntegrable _ _) fun u hu =>
      mul_le_mul_of_nonneg_left (diagonal_inner hm ha ha' hb hh hu) (by linarith [hu.1]))
  simp_rw [mul_left_comm (2*(_+1)) h]
  rw [intervalIntegral.integral_const_mul, weighted_quadratic_mean b h C (m*d) (-2)]
  have h1 := mul_le_mul_of_nonneg_right hd' (sq_nonneg h)
  have h2 : 0 ≤ m*d*h^3 := by positivity
  have h3 : m*Q-3*h^2 ≤ C + (-2)*h^2/12 := by unfold C; linarith only [h1,sq_nonneg h]
  change _ * h * (m*Q-3*h^2) ≤ _
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hv) hh.le,
    mul_nonneg hh.le h2]

end TwoSieve
