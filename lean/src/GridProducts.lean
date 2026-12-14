import GridSharedCost
import GridDot

namespace TwoSieve.Grid
open Finset

def rate (f : ℕ → ℕ) (k : ℕ) := up (10^24) (f k)
def qStride (q : ℕ → ℕ) (r k : ℕ) := q (4*k+r)
def leftCost (w : ℕ → ℕ) (j : ℕ) := w j ^ 2 * (2*mid j+1)
def mainCost (w : ℕ → ℕ) (j : ℕ) := w j ^ 2 * mid j
def rightCost (w : ℕ → ℕ) (j : ℕ) := w j ^ 2 * (2*mid j-1)

def DiagonalOK (ql : ℕ → ℕ) := ∀ k, 4000 ≤ k → k ≤ 18000 → 6000000000 ≤ ql k
def SmallEntries (g : ℕ → ℕ) := ∀ k, g k ≤ 10^24

lemma rate_small (f : ℕ → ℕ) : SmallEntries (rate f) := by
  intro k
  unfold rate up
  rcases Nat.eq_zero_or_pos (f k) with h | h
  · simp [h]
  rw [Nat.le_iff_lt_add_one, Nat.div_lt_iff_lt_mul h]
  rw [Nat.add_mul, one_mul]
  have hp := Nat.mul_le_mul_left (10^24) h
  omega

private lemma total_range (g : ℕ → ℕ) : total g = ∑ j ∈ range 1000, g j :=
  fastSum_eq 1000 g

variable {f w ql qr : ℕ → ℕ} {i : ℕ}

lemma RowOK.weight_all (H : RowOK i f w) (j : ℕ) (hj : j < 1000) : w j ≤ 10^10 := by
  rcases Nat.eq_zero_or_pos (w j) with h | h
  · rw [h]; exact Nat.zero_le _
  exact (H.weight j (mem_filter.mpr ⟨mem_range.mpr hj,h⟩)).2

lemma RowOK.cost_all (H : RowOK i f w) (j : ℕ) (hj : j < 1000) :
    leftCost w j ≤ 10^25 ∧ mainCost w j ≤ 10^25 ∧ rightCost w j ≤ 10^25 := by
  have h := Nat.pow_le_pow_left (H.weight_all j hj) 2
  have hu (k : ℕ) (hk : k ≤ 4000) : w j ^ 2 * k ≤ 10^25 :=
    (Nat.mul_le_mul h hk).trans (by norm_num)
  unfold leftCost mainCost rightCost mid
  exact ⟨hu _ (by omega), hu _ (by omega), hu _ (by omega)⟩

lemma RowOK.expense_eq (H : RowOK i f w) :
    expense f w i =
      dotRead (dotPack (leftCost w)) (reversed (rate f) (i-1)) +
      8 * dotRead (dotPack (mainCost w)) (reversed (rate f) i) +
      dotRead (dotPack (rightCost w)) (reversed (rate f) (i+1)) := by
  rw [expense, total_range, dotRead_eq (fun j hj => (H.cost_all j hj).1) (fun _ _ => rate_small f _),
    dotRead_eq (fun j hj => (H.cost_all j hj).2.1) (fun _ _ => rate_small f _),
    dotRead_eq (fun j hj => (H.cost_all j hj).2.2) (fun _ _ => rate_small f _),
    mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hi := H.lo
  rw [mem_range] at hj
  rw [show i-1-j = i-j-1 by omega, show i+1-j = i-j+1 by omega]
  unfold leftCost mainCost rightCost rate priceDen denominator
  ring

lemma offset_index (hi : 4000 ≤ i) {j : ℕ} (hj : j < 1000) :
    offset i j = 4*((2*i-1)/4-j)+(2*i-1)%4 := by
  unfold offset mid
  omega

lemma RowOK.linear_eq (H : RowOK i f w) (hr : SmallEntries qr) :
    linearSum qr w i = dotRead (dotPack w) (reversed (qStride qr ((2*i-1)%4)) ((2*i-1)/4)) +
      total w * 1000000 := by
  rw [linearSum, total_range, total_range, dotRead_eq (g := qStride qr ((2*i-1)%4))
    (fun j hj => (H.weight_all j hj).trans (by norm_num)) (fun _ _ => hr _),
    sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [offset_index H.lo (mem_range.mp hj), qStride, mul_add]

lemma RowOK.diagonal_ok (H : RowOK i f w) (hd : DiagonalOK ql) (j : ℕ) (hj : j < 1000) :
    6000000000 ≤ mid j * ql (offset i j) := by
  have hi := H.lo
  have he := H.hi
  exact (hd (offset i j) (by unfold offset mid; omega) (by unfold offset mid; omega)).trans
    (Nat.le_mul_of_pos_left _ (by unfold mid; omega))

lemma RowOK.diagonal_eq (H : RowOK i f w) (hl : SmallEntries ql) (hd : DiagonalOK ql) :
    diagonalSum ql w i = dotRead (dotPack (mainCost w))
      (reversed (qStride ql ((2*i-1)%4)) ((2*i-1)/4)) -
      total (fun j => w j ^ 2) * 6000000000 := by
  rw [diagonalSum, total_range, total_range, dotRead_eq (g := qStride ql ((2*i-1)%4))
    (fun j hj => (H.cost_all j hj).2.1) (fun _ _ => hl _), sum_mul]
  apply Nat.eq_sub_of_add_eq
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [← mul_add, Nat.sub_add_cancel (H.diagonal_ok hd j (mem_range.mp hj)),
    offset_index H.lo (mem_range.mp hj), qStride, mainCost, mul_assoc]

end TwoSieve.Grid
