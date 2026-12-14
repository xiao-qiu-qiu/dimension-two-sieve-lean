import GridDotDefs
import GridFastPack
import Mathlib.Algebra.BigOperators.Intervals

/-! Packed sliding inner products and the matching update of the q window. -/
namespace TwoSieve.Grid
open Finset

private theorem slide_window (a b : ℕ → ℕ) {width n : ℕ}
    (h₀ : a 0 < 2^width) (h : ∀ j < n, b j = a (j+1)) :
    (∑ j ∈ range (n+1), b j <<< (width*j)) =
      ((∑ j ∈ range (n+1), a j <<< (width*j)) >>> width) + (b n <<< (width*n)) := by
  have split : (∑ j ∈ range (n+1), a j <<< (width*j)) =
      a 0 + 2^width * (∑ j ∈ range n, b j <<< (width*j)) := by
    rw [sum_range_succ', add_comm, mul_zero, Nat.shiftLeft_zero, mul_sum]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [h j (mem_range.mp hj), Nat.shiftLeft_eq, Nat.shiftLeft_eq, mul_add, mul_one, pow_add]
    ring
  rw [split, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt h₀, zero_add, sum_range_succ]

variable {a g ql : ℕ → ℕ} {i : ℕ}

private lemma reversed_eq (g : ℕ → ℕ) (i : ℕ) :
    reversed g i = ∑ j ∈ range 1000, g (i-(999-j)) <<< (192*j) := by
  rw [reversed, fastSum_eq, ← sum_range_reflect (fun j => g (i-j) <<< (192*(999-j))) 1000]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  change g (i-(999-j)) <<< (192*(999-(999-j))) = _
  rw [Nat.sub_sub_self (by omega)]

theorem reversed_step (hg : g (i-999) < 2^192) :
    reversed g (i+1) = (reversed g i >>> 192) + (g (i+1) <<< (192*999)) := by
  rw [reversed_eq, reversed_eq]
  exact slide_window (fun j => g (i-(999-j))) (fun j => g (i+1-(999-j))) (n := 999)
    hg (by intro j hj; congr 1; omega)

theorem fastQ_step (hi : 4000 ≤ i) (hq : ql (2*i+1-8000) < 2^160) :
    fastQ ql (i+10) = (fastQ ql i >>> 160) + (ql (2*(i+10)+1) <<< (160*400)) := by
  rw [fastQ, fastQ, fastSum_eq, fastSum_eq]
  exact slide_window (fun j => ql (2*i+1-20*(400-j)))
    (fun j => ql (2*(i+10)+1-20*(400-j))) (n := 400) hq (by intro j hj; congr 1; omega)

private lemma packed_inner {n B : ℕ} (hn : 0 < n) (u v : ℕ → ℕ)
    (h : (∑ j ∈ range (n+1), u j) * (∑ k ∈ range (n+1), v k) < B) :
    ((∑ j ∈ range (n+1), u j * B^j) * (∑ k ∈ range (n+1), v k * B^(n-k)) / B^n) % B =
      ∑ j ∈ range (n+1), u j * v j := by
  let S := range (n+1) ×ˢ range (n+1)
  let c (p : ℕ × ℕ) := u p.1 * v p.2
  let e (p : ℕ × ℕ) := p.1 + (n-p.2)
  have hs : ∑ p ∈ S, c p < B := by
    rw [sum_mul] at h
    simpa only [S, c, sum_product, mul_sum] using h
  have hm : (∑ j ∈ range (n+1), u j * B^j) * (∑ k ∈ range (n+1), v k * B^(n-k)) =
      ∑ p ∈ S, c p * B^(e p) := by
    rw [sum_mul, sum_product]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [c, e, pow_add]
    ring
  rw [hm, pack_digit S c e hn hs, sum_product]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_eq_single_of_mem j hj]
  · rw [ite_eq_left (by unfold e; simp only [mem_range] at hj; omega)]
  · intro k hk hk'
    exact ite_eq_right (by unfold e; simp only [mem_range] at hk; omega)

theorem dotRead_eq (ha : ∀ j < 1000, a j ≤ 10^25)
    (hg : ∀ j < 1000, g (i-j) ≤ 10^24) :
    dotRead (dotPack a) (reversed g i) = ∑ j ∈ range 1000, a j * g (i-j) := by
  have hu : ∑ j ∈ range 1000, a j ≤ 1000 * 10^25 := by
    simpa only [sum_const, card_range, smul_eq_mul] using
      (sum_le_sum fun j (hj : j ∈ range 1000) => ha j (mem_range.mp hj))
  have hv : ∑ j ∈ range 1000, g (i-j) ≤ 1000 * 10^24 := by
    simpa only [sum_const, card_range, smul_eq_mul] using
      (sum_le_sum fun j (hj : j ∈ range 1000) => hg j (mem_range.mp hj))
  have h := lt_of_le_of_lt (Nat.mul_le_mul hu hv)
    (show 1000 * 10^25 * (1000 * 10^24) < 2^192 by norm_num)
  rw [dotRead, dotPack, reversed, fastSum_eq, fastSum_eq, Nat.shiftRight_eq_div_pow]
  simp only [Nat.shiftLeft_eq, pow_mul]
  exact packed_inner (by decide : 0 < 999) a (fun j => g (i-j)) h

end TwoSieve.Grid
