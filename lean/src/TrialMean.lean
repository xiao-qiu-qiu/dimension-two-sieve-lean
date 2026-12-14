import Prices
import TrialSquare
import TrialDiagonal
import TrialPair

namespace TwoSieve.Trial
open Finset MeasureTheory
noncomputable section

variable (T : Trial) {μ : Measure ℝ} {b h : ℝ}

def diagonal (μ : Measure ℝ) (j : ℕ) (u : ℝ) :=
  ∫ t in T.a j..T.b j, t * T.x j ^ 2 * q μ (u-2*t)

def diagBound (μ : Measure ℝ) (b h : ℝ) :=
  ∑ j ∈ T.s, h*T.x j^2*((T.a j+h/2)*q μ (b+h/2-2*(T.a j+h/2))-3*h^2)

lemma diagonal_continuous (hm : Law μ) (j : ℕ) : Continuous (T.diagonal μ j) := by
  have hq := hm.q_continuous
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun u t => t * T.x j^2 * q μ (u-2*t)) (by unfold Function.uncurry; fun_prop) _ _

lemma J_continuous (hm : Law μ) : Continuous (T.J μ) :=
  continuous_finsetSum T.s (fun j _ => T.diagonal_continuous hm j)

lemma K_continuous (hm : Law μ) : Continuous (T.K μ) := by
  have hq := hm.q_continuous
  unfold K
  refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ => ?_
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry
  fun_prop

theorem J_mean (hm : Law μ) (hb : 4 ≤ b) (hh : 0 < h)
    (hw : ∀ j ∈ T.s, T.b j = T.a j+h) :
    ((b+h+1)^2-(b+1)^2)*T.diagBound μ b h ≤ ∫ u in b..b+h, 2*(u+1)*T.J μ u := by
  have hi (j : ℕ) (_ : j ∈ T.s) :
      IntervalIntegrable (fun u => 2*(u+1)*T.diagonal μ j u) volume b (b+h) :=
    ((continuous_const.mul (continuous_id.add continuous_const)).mul
      (T.diagonal_continuous hm j)).intervalIntegrable _ _
  change _ ≤ ∫ u in b..b+h, 2*(u+1)*∑ j ∈ T.s, T.diagonal μ j u
  simp_rw [mul_sum]
  rw [intervalIntegral.integral_finsetSum hi, diagBound, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have he (u : ℝ) : T.diagonal μ j u =
      (T.x j)^2 * ∫ t in T.a j..T.a j+h, t*q μ (u-2*t) := by
    rw [diagonal, hw j hj, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    ring
  simp_rw [he, mul_left_comm (2*(_+1)) (T.x j^2)]
  rw [intervalIntegral.integral_const_mul]
  obtain ⟨ha,_,ha'⟩ := T.bounds j hj
  rw [hw j hj] at ha'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hm.diagonal_cell (T.hδ.le.trans ha) ha' hb hh) (sq_nonneg _))
  exact le_of_eq (by ring)

namespace Prices
variable {T : Trial} (F : Prices T b h)

private lemma objective_mean (hm : Law μ) (hb : 4 ≤ b) (hb' : b+h ≤ 9) :
    (∫ u in b..b+h, 2*(u+1)*upper u) ≤
    (∫ u in b..b+h, 2*(u+1)*T.square μ u) - ((b+h+1)^2-(b+1)^2)*(4*T.D) -
    2*(∫ u in b..b+h, 2*(u+1)*T.J μ u) - 4*(∫ u in b..b+h, 2*(u+1)*T.K μ u) +
    2*(∫ u in b..b+h, 2*(u+1)*T.cost (F.L u)) := by
  let w := fun u : ℝ => 2*(u+1)
  have hw : Continuous w := by unfold w; fun_prop
  have hle := le_add_of_nonneg_right (a := b) F.step.le
  have hu : AntitoneOn upper (Set.uIcc b (b+h)) := by
    rw [Set.uIcc_of_le hle]
    exact upper_anti.mono fun x hx => (show 0 < b by linarith).trans_le hx.1
  have hs : IntervalIntegrable (fun u => w u*T.square μ u) volume b (b+h) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hle]
    exact hw.continuousOn.mul ((T.square_continuous hm).mono fun _ hx => hb.trans hx.1)
  have hd : IntervalIntegrable (fun u => w u*(4*T.D)) volume b (b+h) :=
    (hw.mul continuous_const).intervalIntegrable _ _
  have hj : IntervalIntegrable (fun u => 2*(w u*T.J μ u)) volume b (b+h) :=
    (continuous_const.mul (hw.mul (T.J_continuous hm))).intervalIntegrable _ _
  have hk : IntervalIntegrable (fun u => 4*(w u*T.K μ u)) volume b (b+h) :=
    (continuous_const.mul (hw.mul (T.K_continuous hm))).intervalIntegrable _ _
  have hv : IntervalIntegrable (fun u => 2*(w u*T.cost (F.L u))) volume b (b+h) :=
    (continuous_const.mul (hw.mul F.continuous_cost)).intervalIntegrable _ _
  have ha := ((hs.sub hd).sub hj).sub hk
  have he := intervalIntegral.integral_mono_on hle
    (hu.intervalIntegrable.continuousOn_mul hw.continuousOn) (ha.add hv)
    (fun u hu => by
      have h := mul_le_mul_of_nonneg_left (F.objective_le hm hu hb hb')
        (show 0 ≤ w u by unfold w; linarith [hu.1])
      unfold objective at h
      linarith only [h])
  have hwint : (∫ u in b..b+h, w u) = (b+h+1)^2-(b+1)^2 := by
    unfold w
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (continuous_id'.intervalIntegrable _ _) intervalIntegrable_const, integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_add ha hv, intervalIntegral.integral_sub ((hs.sub hd).sub hj) hk,
    intervalIntegral.integral_sub (hs.sub hd) hj, intervalIntegral.integral_sub hs hd,
    intervalIntegral.integral_mul_const, hwint, intervalIntegral.integral_const_mul 2,
    intervalIntegral.integral_const_mul 4, intervalIntegral.integral_const_mul 2] at he
  exact he

theorem mean_le (hm : Law μ) (hb : 4 ≤ b) (hb' : b+h ≤ 9) (hD : T.D ≤ 1/40)
    {P J K V : ℝ}
    (hp : T.square μ (b+h/2) + h^2/12 ≤ P) (hj : J ≤ T.diagBound μ b h)
    (hk : ((b+h+1)^2-(b+1)^2)*K ≤ ∫ u in b..b+h, 2*(u+1)*T.K μ u)
    (hv : F.costBound ≤ V) :
    (∫ u in b..b+h, 2*(u+1)*upper u) ≤
      ((b+h+1)^2-(b+1)^2)*(P-4*T.D-2*J-4*K+2*V) := by
  have hh := F.step
  have hw : 0 ≤ (b+h+1)^2-(b+1)^2 := by nlinarith
  have hm₁ := (T.square_midpoint hm hD hb hh hb').trans (mul_le_mul_of_nonneg_left hp hw)
  have hm₂ := (mul_le_mul_of_nonneg_left hj hw).trans (T.J_mean hm hb hh F.width)
  have hm₃ := (F.cost_mean hb).trans (mul_le_mul_of_nonneg_left hv hw)
  linarith only [F.objective_mean hm hb hb',hm₁,hm₂,hk,hm₃]

end Prices
end
end TwoSieve.Trial
