import GridTrial

/-! Integer upper and lower sums for the one-variable terms of the trial. -/

namespace TwoSieve.Grid
open Finset MeasureTheory

def total (g : ℕ → ℕ) : ℕ := Nat.rec 0 (fun j n => n+g j) 1000

lemma total_active (w g : ℕ → ℕ) (hz : ∀ j, w j = 0 → g j = 0) :
    (total g:ℝ) = ∑ j ∈ active w, (g j:ℝ) := by
  have h (n : ℕ) : Nat.rec 0 (fun j a => a+g j) n = ∑ j ∈ range n, g j := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ← ih]
  rw [total, h, Nat.cast_sum, active, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : 0 < w j
  · rw [ite_eq_left hj]
  · rw [ite_eq_right hj, hz j (by omega), Nat.cast_zero]

def mid (j : ℕ) := 2*j+1
def offset (i j : ℕ) := mid i - 2*mid j

def linearSum (qr w : ℕ → ℕ) (i : ℕ) :=
  total fun j => w j * (qr (offset i j) + 1000000)

def account (qr w : ℕ → ℕ) (i : ℕ) := 10^12 + up (2*linearSum qr w i) (10^13)

def squareSum (ql qr w : ℕ → ℕ) (i : ℕ) :=
  up (account qr w i ^ 2) (ql (mid i)) + 83334

def diagonalSum (ql w : ℕ → ℕ) (i : ℕ) :=
  total fun j => w j ^ 2 * (mid j * ql (offset i j) - 6000000000)

def costSum (w e : ℕ → ℕ) := total fun j => w j * e j * mid j

variable {f w ql qr : ℕ → ℕ} {i j : ℕ} {μ : Measure ℝ}

theorem RowOK.total_eq (H : RowOK i f w) : H.trial.D = (total w : ℝ)/10^13 := by
  rw [Trial.D, total_active w w (fun _ h => h), sum_div]
  refine sum_congr rfl fun j _ => ?_
  change (node (j+1)-node j)*((w j:ℝ)/10^10) = _
  rw [node_step]
  ring

private lemma offset_eq (hi : 4000 ≤ i) (hj : j < 1000) :
    (offset i j:ℝ)/2000 = node i + 1/1000/2 - (node j+node (j+1)) := by
  unfold offset mid node
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

private lemma offset_le (hi : i < 9000) (j : ℕ) : offset i j ≤ 18000 := by
  unfold offset mid
  omega

theorem RowOK.linear_bound (H : RowOK i f w) (hm : Law μ)
    (hqr : ∀ j : ℕ, j ≤ 18000 → q μ (j/2000)*10^12 ≤ (qr j : ℝ)) :
    H.trial.Pq μ (node i + 1/1000/2) ≤ (linearSum qr w i:ℝ)/10^25 := by
  refine (H.trial.Pq_midpoint hm (by linarith [node_ge_four H.lo])).trans ?_
  rw [linearSum, total_active w _ (by intro j h; simp [h]), sum_div]
  refine sum_le_sum fun j hj => ?_
  have h := hqr (offset i j) (offset_le H.hi j)
  rw [offset_eq H.lo (active_lt hj)] at h
  change (node (j+1)-node j)*((w j:ℝ)/10^10)*
    (q μ (node i+1/1000/2-(node j+node (j+1)))+(node (j+1)-node j)^2) ≤ _
  rw [node_step]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (w j))]

private lemma square_upper {p x : ℝ} {a d : ℕ} (hp : 0 ≤ p)
    (hpa : 1+2*p ≤ (a:ℝ)/10^12) (hd : 0 < d) (hx : (d:ℝ) ≤ x*10^12) :
    (1+2*p)^2/x + (1/1000:ℝ)^2/12 ≤ ((up (a^2) d + 83334 : ℕ):ℝ)/10^12 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hx' : 0 < x := by linarith
  have hu : (a:ℝ)^2 ≤ (up (a^2) d:ℝ)*d := by exact_mod_cast up_spec (a^2) d hd
  have h₀ := pow_le_pow_left₀ (by positivity) hpa 2
  have h₁ := hu.trans (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))
  have h₂ : (1+2*p)^2/x ≤ (up (a^2) d:ℝ)/10^12 := by
    rw [div_le_iff₀ hx']
    linarith only [h₀,h₁]
  push_cast
  linarith only [h₂]

theorem RowOK.square_bound (H : RowOK i f w) (hm : Law μ)
    (hql : ∀ j ≤ 18000, (ql j : ℝ) ≤ q μ (j/2000)*10^12)
    (hqr : ∀ j : ℕ, j ≤ 18000 → q μ (j/2000)*10^12 ≤ (qr j : ℝ))
    (hd : 0 < ql (mid i)) :
    H.trial.square μ (node i+1/1000/2) + (1/1000:ℝ)^2/12 ≤
      (squareSum ql qr w i:ℝ)/10^12 := by
  apply square_upper _ _ hd
  · have hi := H.hi
    have h := hql (mid i) (by unfold mid; omega)
    rwa [show (mid i:ℝ)/2000 = node i+1/1000/2 by unfold mid node; push_cast; ring] at h
  · refine sum_nonneg fun j hj => ?_
    exact intervalIntegral.integral_nonneg (H.trial.bounds j hj).2.1.le
      (fun _ _ => mul_nonneg (H.trial.hx j hj).1 (q_nonneg _ _))
  · have h : 2*(linearSum qr w i:ℝ) ≤
        (up (2*linearSum qr w i) (10^13):ℝ)*10^13 := by
      exact_mod_cast up_spec (2*linearSum qr w i) (10^13) (by norm_num)
    refine (add_le_add_right (mul_le_mul_of_nonneg_left
      (H.linear_bound hm hqr) (by norm_num : (0:ℝ) ≤ 2)) 1).trans ?_
    rw [account, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_div_assoc]
    refine (add_le_add_right (div_le_div_of_nonneg_right h
      (by norm_num : (0:ℝ) ≤ 10^25)) 1).trans_eq ?_
    ring

theorem RowOK.diagonal_bound (H : RowOK i f w)
    (hql : ∀ j ≤ 18000, (ql j : ℝ) ≤ q μ (j/2000)*10^12)
    (hd : ∀ j ∈ active w, 6000000000 ≤ mid j * ql (offset i j)) :
    (diagonalSum ql w i:ℝ)/(2*10^38) ≤ H.trial.diagBound μ (node i) (1/1000) := by
  rw [diagonalSum, total_active w _ (by intro j h; simp [h]), sum_div, Trial.diagBound]
  refine sum_le_sum fun j hj => ?_
  have h := hql (offset i j) (offset_le H.hi j)
  rw [offset_eq H.lo (active_lt hj), node_succ,
    show node j+(node j+1/1000) = 2*(node j+1/1000/2) by ring] at h
  change _ ≤ 1/1000*((w j:ℝ)/10^10)^2*
    ((node j+1/1000/2)*q μ (node i+1/1000/2-2*(node j+1/1000/2))-3*(1/1000)^2)
  rw [Nat.cast_mul, Nat.cast_sub (hd j hj), Nat.cast_mul]
  have hx := mul_le_mul_of_nonneg_left h
    (show (0:ℝ) ≤ (w j:ℝ)^2 * (mid j:ℝ) by positivity)
  unfold node mid at hx ⊢
  push_cast at hx ⊢
  linarith only [hx]

end TwoSieve.Grid
