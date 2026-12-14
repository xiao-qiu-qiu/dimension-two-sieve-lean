import GridFast
import GridTrial

/-! Extract a coefficient without carries, then specialize to the two endpoints of each cell. -/
namespace TwoSieve.Grid
open Finset MeasureTheory

lemma fastSum_eq (n : ℕ) (f : ℕ → ℕ) : fastSum n f = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [fastSum]
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

theorem pack_digit {α : Type} (s : Finset α) (a e : α → ℕ)
    {B t : ℕ} (ht : 0 < t) (ha : ∑ j ∈ s, a j < B) :
    ((∑ j ∈ s, a j * B^(e j)) / B^t) % B =
      ∑ j ∈ s, if e j = t then a j else 0 := by
  let low (j : α) := if e j < t then a j * B^(e j) else 0
  let mid (j : α) := if e j = t then a j else 0
  let high (j : α) := if t < e j then a j * B^(e j-(t+1)) else 0
  have hb : 0 < B := lt_of_le_of_lt (Nat.zero_le _) ha
  have split (j : α) : a j * B^(e j) = low j + B^t * (mid j + B * high j) := by
    unfold low mid high
    rcases lt_trichotomy (e j) t with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h, mul_comm]
    · rw [ite_eq_right h.not_gt, ite_eq_right h.ne', ite_eq_left h, zero_add, zero_add]
      conv_lhs => rw [← Nat.add_sub_of_le h, pow_add, pow_succ]
      ring
  have hl : ∑ j ∈ s, low j < B^t := by
    calc
      _ ≤ ∑ j ∈ s, a j * B^(t-1) := by
        refine sum_le_sum fun j _ => ?_
        unfold low
        split
        · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by omega))
        · exact Nat.zero_le _
      _ < B * B^(t-1) := by
        rw [← sum_mul]
        exact Nat.mul_lt_mul_of_pos_right ha (by positivity)
      _ = B^t := by rw [← pow_succ', Nat.sub_add_cancel ht]
  have hm : ∑ j ∈ s, mid j < B := by
    refine lt_of_le_of_lt (sum_le_sum fun j _ => ?_) ha
    unfold mid
    split <;> omega
  simp_rw [split, sum_add_distrib, ← mul_sum]
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hl, zero_add,
    sum_add_distrib, ← mul_sum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]

private lemma triple_sum {α : Type} (s : Finset α) (a Q : α → ℕ) (t : Finset ℕ)
    (f : ℕ → ℕ) :
    (∑ j ∈ s, a j) * (∑ k ∈ s, Q k) * (∑ l ∈ t, f l) =
      ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ t, a j * Q k * f l := by
  rw [sum_mul, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum (s := s), sum_mul]
  simp_rw [mul_sum]

private theorem pack_product {α : Type} (s : Finset α) (a e : α → ℕ) (Q : ℕ → ℕ)
    {B t : ℕ} (ht : 0 < t) (he : ∀ j ∈ s, e j + e j ≤ t)
    (ha : (∑ j ∈ s, a j) * (∑ j ∈ s, a j) * (∑ l ∈ range (t+1), Q l) < B) :
    ((∑ j ∈ s, a j * B^(e j)) * (∑ j ∈ s, a j * B^(e j)) *
      (∑ l ∈ range (t+1), Q l * B^l) / B^t) % B =
      ∑ j ∈ s, ∑ k ∈ s, a j * a k * Q (t-(e j + e k)) := by
  let S := s ×ˢ (s ×ˢ range (t+1))
  let A (z : α × α × ℕ) := a z.1 * a z.2.1 * Q z.2.2
  let E (z : α × α × ℕ) := e z.1 + e z.2.1 + z.2.2
  have hh : ∑ z ∈ S, A z < B := by
    simpa only [S, A, sum_product, triple_sum] using ha
  have hmul : (∑ j ∈ s, a j * B^(e j)) * (∑ j ∈ s, a j * B^(e j)) *
      (∑ l ∈ range (t+1), Q l * B^l) = ∑ z ∈ S, A z * B^(E z) := by
    rw [triple_sum]
    simp only [S, A, E, sum_product, pow_add]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    ring
  rw [hmul, pack_digit S A E ht hh]
  simp only [S, A, E, sum_product]
  refine sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  have h₁ := he j hj
  have h₂ := he k hk
  rw [sum_eq_single_of_mem (t-(e j+e k)) (mem_range.mpr (by omega)), ite_eq_left (by omega)]
  intro l _ hl
  exact ite_eq_right (by omega)

private def radix : ℕ := 2^160
private def ends (w : ℕ → ℕ) := active w ×ˢ range 2
private def coeff (w : ℕ → ℕ) (p : ℕ × ℕ) := w p.1 * endWeight p.1 p.2
private def idx (p : ℕ × ℕ) := p.1/5 + p.2
private def qrev (ql : ℕ → ℕ) (i l : ℕ) := ql (2*i+1 - 20*(400-l))

set_option maxRecDepth 4096

lemma fastSum_active (w : ℕ → ℕ) (f : ℕ → ℕ) (hz : ∀ j, w j = 0 → f j = 0) :
    fastSum 1000 f = ∑ j ∈ active w, f j := by
  rw [fastSum_eq]
  refine (sum_subset (filter_subset _ _) ?_).symm
  intro j hj h0
  exact hz j (Nat.eq_zero_of_not_pos fun hp => h0 (mem_filter.mpr ⟨hj,hp⟩))

private lemma fastA_eq (w : ℕ → ℕ) :
    fastA w = ∑ p ∈ ends w, coeff w p * radix ^ idx p := by
  rw [fastA, fastSum_active w _ (by intro j h; simp [h, Nat.shiftLeft_eq]), ends, sum_product]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_range_succ, sum_range_one]
  simp only [coeff, idx, Nat.shiftLeft_eq, radix, pow_mul, pow_succ, add_zero]
  ring

private lemma fastQ_eq (ql : ℕ → ℕ) (i : ℕ) :
    fastQ ql i = ∑ l ∈ range 401, qrev ql i l * radix ^ l := by
  simp only [fastQ, fastSum_eq, qrev, radix, Nat.shiftLeft_eq, pow_mul]

variable {i : ℕ} {f w ql : ℕ → ℕ} {μ : Measure ℝ}

private lemma coeff_bound (H : RowOK i f w) :
    ∑ p ∈ ends w, coeff w p ≤ 2*10^14 := by
  have hb : (ends w).card ≤ 2000 := by
    rw [ends, card_product, card_range]
    have h : (active w).card ≤ 1000 := card_filter_le _ _ |>.trans (card_range _).le
    omega
  calc
    _ ≤ ∑ _p ∈ ends w, 10^10 * 10 := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨hp₁, _⟩ := mem_product.mp (show p ∈ active w ×ˢ range 2 from hp)
      exact Nat.mul_le_mul (H.weight p.1 hp₁).2 (by unfold endWeight; split <;> omega)
    _ ≤ 2*10^14 := by rw [sum_const, smul_eq_mul]; omega

private lemma qrev_bound (H : RowOK i f w) (hm : Law μ)
    (hql : ∀ j ≤ 18000, (ql j:ℝ) ≤ q μ (j/2000)*10^12) :
    ∑ l ∈ range 401, qrev ql i l ≤ 401 * (26 * 10^12) := by
  calc
    _ ≤ ∑ _l ∈ range 401, 26 * 10^12 := by
      refine sum_le_sum fun l _ => ?_
      have hi := H.hi
      have h : (qrev ql i l : ℝ) ≤ 26 * 10^12 :=
        (hql _ (by omega : 2*i+1-20*(400-l) ≤ 18000)).trans
          (mul_le_mul_of_nonneg_right ((hm.q_le_A _).trans A_lt_26.le) (by positivity))
      exact_mod_cast h
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]

def endPair (ql : ℕ → ℕ) (i j k : ℕ) : ℕ :=
  ∑ e ∈ range 2, ∑ r ∈ range 2, endWeight j e * endWeight k r *
    ql (2*i+1-20*(j/5+e+(k/5+r)))

set_option exponentiation.threshold 64000 in
theorem fastGross_eq (H : RowOK i f w) (hm : Law μ)
    (hql : ∀ j ≤ 18000, (ql j:ℝ) ≤ q μ (j/2000)*10^12) :
    fastGross ql w i = ∑ j ∈ active w, ∑ k ∈ active w, w j * w k * endPair ql i j k := by
  have he (p : ℕ × ℕ) (hp : p ∈ ends w) : idx p + idx p ≤ 400 := by
    rw [ends, mem_product, mem_range] at hp
    have h := active_lt hp.1
    have h' := hp.2
    unfold idx
    omega
  have hsum := coeff_bound H
  have ha : (∑ p ∈ ends w, coeff w p) * (∑ p ∈ ends w, coeff w p) *
      (∑ l ∈ range 401, qrev ql i l) < radix := by
    refine lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul hsum hsum) (qrev_bound H hm hql)) ?_
    norm_num [radix]
  unfold fastGross
  dsimp only
  rw [Nat.shiftRight_eq_div_pow, fastA_eq, fastQ_eq,
    show (2:ℕ)^64000 = radix^400 by rw [radix, ← pow_mul]]
  change _ % radix = _
  rw [pack_product (ends w) (coeff w) idx (qrev ql i) (by decide : 0 < 400) he ha]
  simp only [ends, sum_product]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  simp only [endPair, mul_sum]
  refine sum_congr rfl fun e he' => sum_congr rfl fun r hr => ?_
  have h₁ := he (j,e) (mem_product.mpr ⟨hj,he'⟩)
  have h₂ := he (k,r) (mem_product.mpr ⟨hk,hr⟩)
  rw [qrev, Nat.sub_sub_self (by omega)]
  unfold coeff idx
  ring

end TwoSieve.Grid
