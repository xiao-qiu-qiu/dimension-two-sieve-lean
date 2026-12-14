import TrialCost
import Dual

namespace TwoSieve.Trial
open Finset MeasureTheory
noncomputable section

structure Prices (T : Trial) (b h : ℝ) where
  l : ℕ → ℝ
  m : ℕ → ℝ
  r : ℕ → ℝ
  step : 0 < h
  width : ∀ j ∈ T.s, T.b j = T.a j + h
  increasing : ∀ j ∈ T.s, 0 < l j ∧ l j ≤ m j ∧ m j ≤ r j
  valid : ∀ j ∈ T.s, ∀ y ∈ Set.Icc (b - T.a j - h) (b - T.a j + h),
    lin3 h (l j) (m j) (r j) (y - (b - T.a j)) ≤ lower y

namespace Prices
variable {T : Trial} {b h : ℝ} (F : Prices T b h)

def L (u : ℝ) (j : ℕ) (t : ℝ) :=
  max (F.l j) (lin3 h (F.l j) (F.m j) (F.r j) (u-t-(b-T.a j)))

def harmonic (j : ℕ) :=
  harmonicR ((2*T.a j + h)/h) (F.l j) (F.m j) (F.r j)

def costBound :=
  ∑ j ∈ T.s, h*(T.a j+h/2)*T.x j^2 * F.harmonic j

lemma positive (u : ℝ) (j : ℕ) (hj : j ∈ T.s) (t : ℝ) : 0 < F.L u j t :=
  (F.increasing j hj).1.trans_le (le_max_left _ _)

lemma on_cell {u : ℝ} (hu : u ∈ Set.Icc b (b+h)) {j : ℕ} (hj : j ∈ T.s)
    {t : ℝ} (ht : t ∈ Set.Icc (T.a j) (T.a j+h)) :
    F.L u j t = lin3 h (F.l j) (F.m j) (F.r j) (u-t-(b-T.a j)) := by
  obtain ⟨_,hl,hr⟩ := F.increasing j hj
  have hh := F.step
  have he : lin3 h (F.l j) (F.m j) (F.r j) (-h) = F.l j := by
    simp [lin3, max_eq_left hh.le, max_eq_right (neg_nonpos.mpr hh.le), hh.ne']
  apply max_eq_right
  exact he.symm.le.trans (lin3_mono hh hl hr (by linarith only [hu.1,ht.2]))

lemma objective_le {μ : Measure ℝ} (hm : Law μ) {u : ℝ} (hu : u ∈ Set.Icc b (b+h))
    (hb : 4 ≤ b) (hb' : b+h ≤ 9) : upper u ≤ T.objective μ u (F.L u) := by
  apply T.upper_le_objective hm (hb.trans hu.1) (hu.2.trans hb')
  · intro j _
    unfold L lin3
    fun_prop
  · exact fun j hj t _ => F.positive u j hj t
  · intro j hj t ht
    rw [F.width j hj] at ht
    rw [F.on_cell hu hj ht]
    exact F.valid j hj _ ⟨by linarith only [hu.1,ht.2], by linarith only [hu.2,ht.1]⟩

def charge (j : ℕ) (u : ℝ) := ∫ t in T.a j..T.b j, t * T.x j^2 / F.L u j t

lemma continuous_charge (j : ℕ) (hj : j ∈ T.s) : Continuous (F.charge j) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  change Continuous (fun p : ℝ × ℝ => p.2*T.x j^2 / F.L p.1 j p.2)
  have hnum : Continuous (fun p : ℝ × ℝ => p.2*T.x j^2) := by fun_prop
  have hden : Continuous (fun p : ℝ × ℝ => F.L p.1 j p.2) := by
    unfold L lin3
    fun_prop
  exact hnum.div hden fun p => (F.positive p.1 j hj p.2).ne'

lemma continuous_cost : Continuous (fun u => T.cost (F.L u)) :=
  continuous_finsetSum T.s F.continuous_charge

lemma charge_mean (hb : 4 ≤ b) (j : ℕ) (hj : j ∈ T.s) :
    (∫ u in b..b+h, 2*(u+1)*F.charge j u) ≤
      ((b+h+1)^2-(b+1)^2)*(h*(T.a j+h/2)*T.x j^2*F.harmonic j) := by
  obtain ⟨hl,hm,hr⟩ := F.increasing j hj
  have hh := F.step
  let f := fun u t => t / lin3 h (F.l j) (F.m j) (F.r j) (u-t-(b-T.a j))
  have he (u : ℝ) (hu : u ∈ Set.Icc b (b+h)) :
      F.charge j u = (∫ t in T.a j..T.a j+h, f u t)*T.x j^2 := by
    rw [charge, F.width j hj, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (le_add_of_nonneg_right hh.le)]
    intro t ht
    dsimp only
    rw [F.on_cell hu hj ht]
    unfold f
    ring
  have he' : (∫ u in b..b+h, 2*(u+1)*F.charge j u) =
      (∫ u in b..b+h, 2*(u+1)*(∫ t in T.a j..T.a j+h, f u t))*T.x j^2 := by
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (le_add_of_nonneg_right hh.le)]
    intro u hu
    dsimp only
    rw [he u hu, mul_assoc (2*(u+1))]
  rw [he']
  have h := trial_cost_lin3 (T.hδ.trans_le (T.bounds j hj).1)
    (by linarith : 0 ≤ b+1) hh hl hm hr
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg (T.x j))).trans_eq (by unfold harmonic; ring)

lemma cost_mean (hb : 4 ≤ b) :
    (∫ u in b..b+h, 2*(u+1)*T.cost (F.L u)) ≤ ((b+h+1)^2-(b+1)^2)*F.costBound := by
  have hi (j : ℕ) (hj : j ∈ T.s) :
      IntervalIntegrable (fun u => 2*(u+1)*F.charge j u) volume b (b+h) :=
    ((continuous_const.mul (continuous_id.add continuous_const)).mul
      (F.continuous_charge j hj)).intervalIntegrable _ _
  change (∫ u in b..b+h, 2*(u+1)*∑ j ∈ T.s, F.charge j u) ≤ _
  simp_rw [mul_sum]
  rw [intervalIntegral.integral_finsetSum hi, costBound, mul_sum]
  exact sum_le_sum (F.charge_mean hb)

end Prices
end
end TwoSieve.Trial
