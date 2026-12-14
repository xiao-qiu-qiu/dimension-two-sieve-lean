import GridFastPack
import TrialPair

/-! Lower bound for the trial integral from the packed, interpolated endpoint sum. -/
namespace TwoSieve.Grid
open Finset MeasureTheory
noncomputable section

private def mid (j : ℕ) : ℝ := ((j:ℝ)+1/2)/1000
private def edge (j e : ℕ) : ℝ := (((j/5+e : ℕ):ℝ))/200

variable {μ : Measure ℝ} {i j k : ℕ} {ql w f : ℕ → ℕ}

private lemma edge_le (hj : j < 1000) {e : ℕ} (he : e ∈ range 2) :
    edge j e ≤ 1 := by
  rw [edge, div_le_one (by norm_num)]
  exact_mod_cast (show j/5+e ≤ 200 by rw [mem_range] at he; omega)

private lemma mid_le (hj : j < 1000) : mid j ≤ 1 := by
  have hj' : (j:ℝ) ≤ 999 := by exact_mod_cast (show j ≤ 999 by omega)
  unfold mid
  linarith

private lemma endWeight_sum (j : ℕ) :
    ∑ e ∈ range 2, (endWeight j e : ℝ) = 10 := by
  rw [sum_range_succ, sum_range_one]
  exact_mod_cast (show endWeight j 0 + endWeight j 1 = 10 by
    simp only [endWeight, ite_true, one_ne_zero, ite_false]
    omega)

private lemma endpoint_interp (hm : Law μ) (hj : j < 1000) {v : ℝ} (hv : 2 ≤ v) :
    ∑ e ∈ range 2, (endWeight j e:ℝ) * q μ (v-2*edge j e) ≤
      10 * (q μ (v-2*mid j) + 1/20000) := by
  let a := v-2*edge j 1
  let b := v-2*edge j 0
  let x := v-2*mid j
  have hj' : (j:ℝ) = 5*((j/5:ℕ):ℝ) + ((j%5:ℕ):ℝ) :=
    by exact_mod_cast (Nat.div_add_mod j 5).symm
  have ha : 0 ≤ a := by unfold a; linarith [edge_le hj (show 1 ∈ range 2 by decide)]
  have hba : b-a = 1/100 := by unfold b a edge; push_cast; ring
  have hbx : b-x = (endWeight j 1:ℝ)/1000 := by
    unfold b x mid edge
    simp only [endWeight, one_ne_zero, ite_false]
    push_cast
    linarith only [hj']
  have hxa : x-a = (endWeight j 0:ℝ)/1000 := by
    have he := endWeight_sum j
    rw [sum_range_succ, sum_range_one] at he
    linarith only [he,hbx,hba]
  have hchord := (abs_le.mp (hm.q_interpolation (a := a) (b := b) (x := x)
    ha (by linarith only [hba])
    ⟨sub_nonneg.mp (by rw [hxa]; positivity), sub_nonneg.mp (by rw [hbx]; positivity)⟩)).1
  rw [hbx, hxa, hba] at hchord
  rw [sum_range_succ, sum_range_one]
  change (endWeight j 0:ℝ)*q μ b + (endWeight j 1:ℝ)*q μ a ≤ 10*(q μ x + 1/20000)
  linarith only [hchord]

private lemma endpoint_pair (hm : Law μ) (hj : j < 1000) (hk : k < 1000)
    {v : ℝ} (hv : 4 ≤ v) :
    ∑ e ∈ range 2, ∑ r ∈ range 2, (endWeight j e:ℝ) * endWeight k r *
        q μ (v-2*edge j e-2*edge k r) ≤
      100*(q μ (v-2*mid j-2*mid k)+1/10000) := by
  calc
    _ ≤ ∑ e ∈ range 2, (endWeight j e:ℝ) *
        (10*(q μ (v-2*edge j e-2*mid k)+1/20000)) := by
      refine sum_le_sum fun e he => ?_
      simp only [mul_assoc, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (endpoint_interp hm hk (by linarith [edge_le hj he]))
        (Nat.cast_nonneg _)
    _ = 10*((∑ e ∈ range 2, (endWeight j e:ℝ)*q μ (v-2*mid k-2*edge j e)) +
        (∑ e ∈ range 2, (endWeight j e:ℝ))/20000) := by
      rw [sum_div, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      rw [show v-2*edge j e-2*mid k = v-2*mid k-2*edge j e by ring]
      ring
    _ ≤ _ := by
      rw [endWeight_sum, show v-2*mid j-2*mid k = v-2*mid k-2*mid j by ring]
      linarith only [endpoint_interp hm hj (show 2 ≤ v-2*mid k by linarith [mid_le hk])]

private lemma endPair_le (H : RowOK i f w) (hm : Law μ)
    (hql : ∀ n ≤ 18000, (ql n:ℝ) ≤ q μ (n/2000)*10^12)
    (hj : j < 1000) (hk : k < 1000) :
    (endPair ql i j k:ℝ) ≤ 10^12 * (100 *
      (q μ (node i+1/1000/2-2*mid j-2*mid k)+1/10000)) := by
  have hv : 4 ≤ node i+1/1000/2 := by linarith [node_ge_four H.lo]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (endpoint_pair hm hj hk hv) (by norm_num))
  rw [endPair, Nat.cast_sum, mul_sum]
  refine sum_le_sum fun e he => ?_
  rw [Nat.cast_sum, mul_sum]
  refine sum_le_sum fun r hr => ?_
  rw [mem_range] at he hr
  have hi := H.lo
  have hi' := H.hi
  let n := 2*i+1-20*(j/5+e+(k/5+r))
  have hn : (n:ℝ)/2000 = node i+1/1000/2-2*edge j e-2*edge k r := by
    unfold n node edge
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have h := hql n (by unfold n; omega)
  rw [hn] at h
  rw [Nat.cast_mul, Nat.cast_mul]
  change (endWeight j e:ℝ)*endWeight k r*ql n ≤ _
  exact (mul_le_mul_of_nonneg_left h (by positivity :
    (0:ℝ) ≤ (endWeight j e:ℝ)*endWeight k r)).trans_eq (by ring)

private lemma fastCell (H : RowOK i f w) (hm : Law μ)
    (hql : ∀ n ≤ 18000, (ql n:ℝ) ≤ q μ (n/2000)*10^12)
    (hj : j < 1000) (hk : k < 1000) :
    ((w j:ℝ)*w k*endPair ql i j k - (w j:ℝ)*w k*10500000000)/10^40 ≤
      ((w j:ℝ)/10^13)*((w k:ℝ)/10^13) *
        (q μ (node i+1/1000/2-2*mid j-2*mid k) - (1/1000)^2/6 - 4*(1/1000)^2) := by
  have h := endPair_le H hm hql hj hk
  have h' : (endPair ql i j k:ℝ) - 10500000000 ≤ 10^14 *
      (q μ (node i+1/1000/2-2*mid j-2*mid k) - (1/1000)^2/6 - 4*(1/1000)^2) := by
    linarith only [h]
  linarith only [mul_le_mul_of_nonneg_left h' (show 0 ≤ (w j:ℝ)*w k by positivity)]

private lemma fastMean (H : RowOK i f w) (hm : Law μ)
    (hql : ∀ n ≤ 18000, (ql n:ℝ) ≤ q μ (n/2000)*10^12)
    (hok : fastValid ql w i = true) :
    (fastTotal ql w i:ℝ)/10^38 ≤ ∑ j ∈ active w, ∑ k ∈ active w,
      ((w j:ℝ)/10^13)*((w k:ℝ)/10^13) *
        (q μ (node i+1/1000/2-2*mid j-2*mid k) - (1/1000)^2/6 - 4*(1/1000)^2) := by
  have hfloor : (fastTotal ql w i:ℝ)*100 ≤ ((fastGross ql w i-fastDebit w:ℕ):ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (fastGross ql w i-fastDebit w) 100
  rw [Nat.cast_sub (of_decide_eq_true hok)] at hfloor
  have hd : (fastDebit w:ℝ) = ∑ j ∈ active w, ∑ k ∈ active w, (w j:ℝ)*w k*10500000000 := by
    rw [fastDebit, fastSum_active w _ (fun _ h => h), Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sum, Nat.cast_ofNat, sq, sum_mul]
    simp_rw [mul_sum, sum_mul]
  refine le_trans (b := ((fastGross ql w i:ℝ)-fastDebit w)/10^40) (by linarith only [hfloor]) ?_
  rw [fastGross_eq H hm hql, hd, Nat.cast_sum, ← sum_sub_distrib, sum_div]
  refine sum_le_sum fun j hj => ?_
  rw [Nat.cast_sum, ← sum_sub_distrib, sum_div]
  refine sum_le_sum fun k hk => ?_
  rw [Nat.cast_mul, Nat.cast_mul]
  exact fastCell H hm hql (active_lt hj) (active_lt hk)

private lemma singleton_block (H : RowOK i f w) (hj : j ∈ active w) :
    H.trial.block id j = {j} := by
  change (active w).filter (fun k => k = j) = {j}
  ext k
  simp only [mem_filter, mem_singleton]
  exact ⟨And.right, fun h => ⟨h.symm ▸ hj, h⟩⟩

private lemma singleton_mass (H : RowOK i f w) (hj : j ∈ active w) :
    H.trial.blockW id j = (w j:ℝ)/10^13 := by
  rw [Trial.blockW, singleton_block H hj, sum_singleton]
  change (node (j+1)-node j)*((w j:ℝ)/10^10) = _
  rw [node_step]
  ring

private lemma singleton_mean (H : RowOK i f w) (hj : j ∈ active w) :
    H.trial.blockM id j = mid j := by
  rw [Trial.blockM, singleton_mass H hj, singleton_block H hj, sum_singleton]
  have hw : 0 < (w j:ℝ) := Nat.cast_pos.mpr (mem_filter.mp hj).2
  change (node (j+1)-node j)*((w j:ℝ)/10^10)*((node j+node (j+1))/2) /
    ((w j:ℝ)/10^13) = mid j
  rw [node_step, node_succ]
  unfold node mid
  field_simp
  ring

/-- Trial integral on a single mesh row, evaluated by one packed product. -/
theorem fast_integral (H : RowOK i f w) (hm : Law μ)
    (hql : ∀ j ≤ 18000, (ql j:ℝ) ≤ q μ (j/2000)*10^12)
    (hok : fastValid ql w i = true) :
    ((node i+1/1000+1)^2-(node i+1)^2)*((fastTotal ql w i:ℝ)/10^38) ≤
      ∫ u in node i..node i+1/1000, 2*(u+1)*H.trial.K μ u := by
  have hc : ∀ j ∈ H.trial.s, node (id j) ≤ H.trial.a j ∧ H.trial.b j ≤ node (id j)+1/1000 :=
    fun j _ => ⟨le_rfl, (node_succ j).le⟩
  refine le_trans ?_ (H.trial.K_block_lower id hm
    (S := active w) (fun _ h => h) hc (node_ge_four H.lo) (by norm_num : (0:ℝ) < 1/1000))
  have hp : 0 ≤ (node i+1/1000+1)^2-(node i+1)^2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (by linarith [node_ge_four H.lo]) (by linarith) 2)
  apply mul_le_mul_of_nonneg_left _ hp
  refine (fastMean H hm hql hok).trans_eq ?_
  refine sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  rw [singleton_mass H hj, singleton_mass H hk, singleton_mean H hj, singleton_mean H hk]

end
end TwoSieve.Grid
