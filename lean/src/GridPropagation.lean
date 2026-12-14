import CellTransfer
import GridStep

/-! Integer Buchstab recurrences on the grid of mesh 1/1000. -/

namespace TwoSieve.Grid
open MeasureTheory

noncomputable def node (i : ℕ) : ℝ := (i : ℝ) / 1000

def LowerOK (f : ℕ → ℕ) : Prop :=
  ∀ i, 4000 ≤ i → i ≤ 30000 → 0 < f i →
    (node i)^2 * ((f i : ℝ)/10^12) ≤ LowerTail (node i)

def UpperOK (a : ℕ → ℕ) : Prop :=
  ∀ i, 3000 ≤ i → i ≤ 29000 →
    UpperTail (node i) ≤ (node i)^2 * ((a i : ℝ)/10^12)

def MeanAt (i t : ℕ) : Prop :=
  (∫ x in node i..node (i+1), 2*(x+1)*upper x) ≤
    ((node (i+1)+1)^2 - (node i+1)^2)*((t : ℝ)/10^12)

def MeanOK (b : ℕ → ℕ) : Prop :=
  ∀ i, 3000 ≤ i → i < 29000 → MeanAt i (b i)

def upperDebit (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  if f (i-1000) = 0 then 0
  else ((3*i+1)*f (i-1000) + (3*i+2)*f (i-999))/3

variable {i l r : ℕ} {μ : Measure ℝ}

theorem node_step (i : ℕ) : node (i+1) - node i = 1/1000 := by
  unfold node
  push_cast
  ring

theorem node_lt_next (i : ℕ) : node i < node (i+1) :=
  sub_pos.mp (by rw [node_step]; norm_num)

theorem node_mono : Monotone node :=
  fun _ _ h => div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

private theorem node_gt_one (hi : 3000 ≤ i) : 1 < node i :=
  lt_of_lt_of_le (by norm_num [node] : 1 < node 3000) (node_mono hi)

private theorem node_shift (hi : 1000 ≤ i) : node (i-1000) + 1 = node i := by
  unfold node
  rw [Nat.cast_sub hi]
  norm_num
  ring

private theorem node_shift_next (hi : 1000 ≤ i) : node (i-1000+1) + 1 = node (i+1) := by
  rw [show i-1000+1 = i+1-1000 by omega, node_shift (by omega)]

theorem mean_min (hl : MeanAt i l) (hr : MeanAt i r) : MeanAt i (min l r) := by
  rcases le_total l r with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

private theorem mean_round {u v : ℝ} (hl : u ≤ (l : ℝ)/10^12) (hr : v ≤ (r : ℝ)/10^12)
    (h : (∫ x in node i..node (i+1), 2*(x+1)*upper x) ≤
      ((node (i+1)+1)^2 - (node i+1)^2)*((u+v)/2)) :
    MeanAt i (up (l+r) 2) := by
  have hw : 0 ≤ (node (i+1)+1)^2 - (node i+1)^2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (by unfold node; positivity)
      (add_le_add_left (node_lt_next i).le 1) 2)
  have hround : (l : ℝ) + r ≤ (up (l+r) 2 : ℝ) * 2 := by
    exact_mod_cast up_spec (l+r) 2 (by norm_num)
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [hl, hr, hround]) hw)

theorem mean_upper {a : ℕ → ℕ} (ha : UpperOK a) (hi : 3000 ≤ i) (hi' : i < 29000) :
    MeanAt i (up (a i + a (i+1)) 2) := by
  have h29 : node (i+1) ≤ 29 := (node_mono hi').trans (by norm_num [node])
  exact mean_round le_rfl le_rfl (upper_cell_integral (node_gt_one hi) (node_lt_next i)
    h29 (ha i hi hi'.le) (ha (i+1) (by omega) hi'))

theorem reciprocal_up {x : ℝ} (hl : 0 < l) (hx : (l : ℝ)/10^12 ≤ x) :
    1/x ≤ (up (10^24) l : ℝ)/10^12 := by
  have hround : (10 : ℝ)^24 ≤ (up (10^24) l : ℝ) * l := by
    exact_mod_cast up_spec (10^24) l hl
  refine (one_div_le_one_div_of_le (by positivity) hx).trans ?_
  rw [div_le_iff₀ (by positivity), div_mul_div_comm, le_div_iff₀ (by positivity), one_mul,
    ← pow_add]
  exact hround

theorem mean_q (hm : Law μ) (hi : 3000 ≤ i) (hl : 500000 < l) (hr : 500000 < r)
    (hql : (l : ℝ)/10^12 ≤ q μ (node i)) (hqr : (r : ℝ)/10^12 ≤ q μ (node (i+1))) :
    MeanAt i (up (up (10^24) (l-500000) + up (10^24) (r-500000)) 2) := by
  have hleft : ((l-500000 : ℕ) : ℝ)/10^12 ≤ q μ (node i) - (node (i+1)-node i)^2/2 := by
    rw [Nat.cast_sub hl.le, node_step]
    norm_num
    linarith only [hql]
  have hright : ((r-500000 : ℕ) : ℝ)/10^12 ≤ q μ (node (i+1)) - (node (i+1)-node i)^2/2 := by
    rw [Nat.cast_sub hr.le, node_step]
    norm_num
    linarith only [hqr]
  have hp := Nat.sub_pos_of_lt hl
  exact mean_round (reciprocal_up hp hleft) (reciprocal_up (Nat.sub_pos_of_lt hr) hright)
    (hm.upper_cell_mean (zero_lt_one.trans (node_gt_one hi)) (node_lt_next i)
      (sub_pos.mp (lt_of_lt_of_le (by positivity) hleft)))

private theorem debit_le (f : ℕ → ℕ) (hf : LowerOK f)
    (hzero : ∀ j, j < 4000 → f j = 0)
    (hmono : ∀ j, 4000 ≤ j → j < 30000 → 0 < f j → f j ≤ f (j+1))
    (hi : 3000 ≤ i) (hi' : i < 29000) :
    (upperDebit f i : ℝ)/10^18 ≤ ∫ y in node i..node (i+1), 2*y*lower (y-1) := by
  unfold upperDebit
  split_ifs with he
  · rw [Nat.cast_zero, zero_div]
    apply intervalIntegral.integral_nonneg (node_lt_next i).le
    intro y hy
    exact mul_nonneg (mul_nonneg (by norm_num) ((zero_lt_one.trans (node_gt_one hi)).le.trans hy.1))
      (lower_nonneg _)
  have hj : 4000 ≤ i-1000 := le_of_not_gt (fun h => he (hzero _ h))
  have hpos := Nat.pos_of_ne_zero he
  have hmono' := hmono (i-1000) hj (by omega) hpos
  have hlr : (f (i-1000) : ℝ)/10^12 ≤ (f (i-1000+1) : ℝ)/10^12 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hmono') (by norm_num)
  have h30 : node (i-1000+1) ≤ 30 :=
    (node_mono (show i-1000+1 ≤ 30000 by omega)).trans (by norm_num [node])
  have hc := lower_cell_integral (node_gt_one (by omega)) (node_lt_next _) h30 hlr
    (hf _ hj (by omega) hpos) (hf _ (by omega) (by omega) (hpos.trans_le hmono'))
  rw [node_shift_next (by omega), node_shift (by omega), node_step] at hc
  refine le_trans ?_ hc
  rw [show i-999 = i-1000+1 by omega]
  let n := (3*i+1)*f (i-1000) + (3*i+2)*f (i-1000+1)
  have hdiv : ((n/3 : ℕ) : ℝ) * 3 ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n 3
  unfold n at hdiv
  unfold node
  push_cast at hdiv ⊢
  linarith only [hdiv]

private theorem upper_tail_bound {f ub : ℕ → ℕ} {init : ℕ}
    (hf : LowerOK f) (hzero : ∀ j, j < 4000 → f j = 0)
    (hmono : ∀ j, 4000 ≤ j → j < 30000 → 0 < f j → f j ≤ f (j+1))
    (hinit : upper 29 ≤ (init : ℝ)/10^12)
    (htop : ub 29000 = 29000^2*init)
    (hstep : ∀ i, 3000 ≤ i → i < 29000 → ub i = ub (i+1) - upperDebit f i)
    (hi : 3000 ≤ i) (hi' : i ≤ 29000) :
    UpperTail (node i) ≤ (ub i : ℝ)/10^18 := by
  refine Nat.decreasingInduction' (motive := fun k => UpperTail (node k) ≤ (ub k : ℝ)/10^18)
    ?_ hi' ?_
  · intro k hk hik ih
    have hk' := hi.trans hik
    have hc := debit_le f hf hzero hmono hk' hk
    have hnat : (ub (k+1) : ℝ) ≤ (ub k : ℝ) + upperDebit f k := by
      exact_mod_cast (show ub (k+1) ≤ ub k + upperDebit f k by rw [hstep k hk' hk]; omega)
    rw [upperTail_split _ (node (k+1)), cellTail]
    linarith only [ih, hc, hnat]
  · rw [htop, show node 29000 = 29 by norm_num [node], UpperTail, cellTail,
      intervalIntegral.integral_same]
    push_cast
    linarith only [hinit]

theorem upper_ok {f ub a : ℕ → ℕ} {init : ℕ}
    (hf : LowerOK f) (hzero : ∀ j, j < 4000 → f j = 0)
    (hmono : ∀ j, 4000 ≤ j → j < 30000 → 0 < f j → f j ≤ f (j+1))
    (hinit : upper 29 ≤ (init : ℝ)/10^12)
    (htop : ub 29000 = 29000^2*init)
    (hstep : ∀ i, 3000 ≤ i → i < 29000 → ub i = ub (i+1) - upperDebit f i)
    (ha : ∀ i, 3000 ≤ i → i ≤ 29000 → a i = up (ub i) (i*i)) : UpperOK a := by
  intro i hi hi'
  refine (upper_tail_bound hf hzero hmono hinit htop hstep hi hi').trans ?_
  have hi0 : 0 < i := by omega
  have hround : (ub i : ℝ) ≤ (a i : ℝ) * (i*i : ℝ) := by
    rw [ha i hi hi']
    exact_mod_cast up_spec (ub i) (i*i) (by positivity)
  unfold node
  linarith only [hround]

private theorem mean_shift {b : ℕ → ℕ} (hb : MeanOK b) (hi : 4000 ≤ i) (hi' : i < 30000) :
    (∫ y in node i..node (i+1), 2*y*upper (y-1)) ≤
      ((2*(i : ℝ)+1) * b (i-1000))/10^18 := by
  have hc := hb (i-1000) (by omega) (by omega)
  unfold MeanAt at hc
  rw [node_shift_next (by omega), node_shift (by omega)] at hc
  have hs : (∫ y in node i..node (i+1), 2*y*upper (y-1)) =
      ∫ x in node (i-1000)..node (i-1000+1), 2*(x+1)*upper x := by
    have h := intervalIntegral.integral_comp_add_right (a := node (i-1000))
      (b := node (i-1000+1)) (fun y => 2*y*upper (y-1)) 1
    rw [node_shift_next (by omega), node_shift (by omega)] at h
    simpa only [add_sub_cancel_right] using h.symm
  rw [hs]
  refine hc.trans_eq ?_
  unfold node
  push_cast
  ring

private theorem lower_top :
    ((30000^2*39404593960-10^10 : ℕ) : ℝ)/10^18 ≤ LowerTail (node 30000) := by
  have h := DimensionTwoSieve.normalization_bounds.1
  have hA : 39404593960/(10 : ℝ)^12 ≤ 1/A := by
    rw [neg_mul, Real.exp_neg, ← one_div] at h
    unfold A
    have he := Real.exp_pos (2 * Real.eulerMascheroniConstant)
    field_simp at h ⊢
    linarith
  rw [show node 30000 = 30 by norm_num [node], LowerTail, cellTail,
    intervalIntegral.integral_same]
  norm_num at hA ⊢
  linarith only [hA]

private theorem lower_tail_bound {b lb : ℕ → ℕ} (hb : MeanOK b)
    (htop : lb 30000 = 30000^2*39404593960-10^10)
    (hstep : ∀ i, 4000 ≤ i → i < 30000 → lb i = lb (i+1)-(2*i+1)*b (i-1000))
    (hi : 4000 ≤ i) (hi' : i ≤ 30000) :
    0 < lb i → (lb i : ℝ)/10^18 ≤ LowerTail (node i) := by
  refine Nat.decreasingInduction' (motive := fun k =>
    0 < lb k → (lb k : ℝ)/10^18 ≤ LowerTail (node k)) ?_ hi' ?_
  · intro k hk hik ih hpos
    have hk' := hi.trans hik
    have hrec := hstep k hk' hk
    have hsub : (2*k+1)*b (k-1000) < lb (k+1) := by omega
    have hn := ih (Nat.zero_le _ |>.trans_lt hsub)
    have hmean := mean_shift hb hk' hk
    have h30 : node (k+1) ≤ 30 := (node_mono hk).trans (by norm_num [node])
    rw [lowerTail_split (node_gt_one (by omega)) (node_lt_next k).le h30, cellTail,
      hrec, Nat.cast_sub hsub.le]
    push_cast
    linarith only [hn, hmean]
  · intro _
    rw [htop]
    exact lower_top

theorem lower_ok {b lb f : ℕ → ℕ} (hb : MeanOK b)
    (htop : lb 30000 = 30000^2*39404593960-10^10)
    (hstep : ∀ i, 4000 ≤ i → i < 30000 → lb i = lb (i+1)-(2*i+1)*b (i-1000))
    (hf : ∀ i, 4000 ≤ i → i ≤ 30000 → f i = lb i/(i*i)) : LowerOK f := by
  intro i hi hi' hpos
  have hround : f i * (i*i) ≤ lb i := by
    rw [hf i hi hi']
    exact Nat.div_mul_le_self _ _
  have hi0 : 0 < i := by omega
  have hp : 0 < lb i := lt_of_lt_of_le (by positivity) hround
  refine le_trans ?_ (lower_tail_bound hb htop hstep hi hi' hp)
  have hround' : (f i : ℝ) * (i*i : ℝ) ≤ (lb i : ℝ) := by exact_mod_cast hround
  unfold node
  linarith only [hround']

end TwoSieve.Grid
