import GridProducts
import GridFastIntegral
import GridWindow
import GridPacked

namespace TwoSieve.Grid
open MeasureTheory

def Ascending (f : ℕ → ℕ) :=
  ∀ a b, 4000 ≤ a → a ≤ b → b ≤ 30000 → f a ≤ f b

def weights (n cut j : ℕ) :=
  if j = 0 ∨ cut ≤ j then 0 else (n >>> (32*j)) % 4294967296

def initGroup (f : ℕ → ℕ) (start stop n cut : ℕ) : Bool :=
  decide (4000+cut ≤ start) && decide (stop ≤ 9000) &&
    decide (0 < f (start-cut)) && decide (total (weights n cut) ≤ 250000000000)

def compareRow (p v t d j k : ℕ) : Bool :=
  decide (12*(p*10^26) + v ≤ 12*(t*10^26 + 4*d*10^25 + j + 4*k))

def baseTest (ql qr f w : ℕ → ℕ) (i t : ℕ) : Bool :=
  fastValid ql w i && compareRow (squareSum ql qr w i) (expense f w i) t
    (total w) (diagonalSum ql w i) (fastTotal ql w i)

private lemma compare_sound {p v t d j k : ℕ} (h : compareRow p v t d j k = true) :
    (p:ℝ)/10^12 - 4*(d/10^13:ℝ) - 2*(j/(2*10^38):ℝ) -
      4*(k/10^38:ℝ) + 2*(v/(24*10^38):ℝ) ≤ (t:ℝ)/10^12 := by
  have hh : 12*((p:ℝ)*10^26) + v ≤ 12*((t:ℝ)*10^26 + 4*(d:ℝ)*10^25 + j + 4*(k:ℝ)) := by
    exact_mod_cast of_decide_eq_true h
  linarith only [hh]

variable {f w ql qr : ℕ → ℕ} {i t start stop n cut : ℕ} {μ : Measure ℝ}

lemma initGroup_sound (ha : Ascending f) (hc : initGroup f start stop n cut = true)
    (hi : start ≤ i) (he : i < stop) :
    RowOK i f (weights n cut) ∧ total (weights n cut) ≤ 250000000000 := by
  simp only [initGroup, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hstart,hstop⟩,hp⟩,ht⟩ := hc
  have hw (j : ℕ) (hj : j ∈ active (weights n cut)) :
      0 < j ∧ j < cut ∧ weights n cut j ≤ 10^10 := by
    have h := (Finset.mem_filter.mp hj).2
    unfold weights at h ⊢
    split at h
    · omega
    · next hn =>
      rw [ite_eq_right hn]
      have hmod := Nat.mod_lt (n >>> (32*j)) (by decide : 0 < 4294967296)
      omega
  refine ⟨⟨by omega, by omega, ?_, ?_⟩, ht⟩
  · exact fun j hj => ⟨(hw j hj).1,(hw j hj).2.2⟩
  · intro j hj
    have h := (hw j hj).2.1
    exact ⟨by omega, hp.trans_le (ha _ _ (by omega) (by omega) (by omega)),
      ha _ _ (by omega) (by omega) (by omega), ha _ _ (by omega) (by omega) (by omega)⟩

theorem baseTest_sound (hm : Law μ)
    (hql : ∀ j ≤ 18000, (ql j:ℝ) ≤ q μ (j/2000)*10^12)
    (hqr : ∀ j : ℕ, j ≤ 18000 → q μ (j/2000)*10^12 ≤ (qr j:ℝ))
    (hdiag : DiagonalOK ql) (hf : LowerOK f) (H : RowOK i f w)
    (ht : total w ≤ 250000000000) (hc : baseTest ql qr f w i t = true) : MeanAt i t := by
  rw [baseTest, Bool.and_eq_true] at hc
  obtain ⟨hk,hcmp⟩ := hc
  have hd : H.trial.D ≤ 1/40 := by
    rw [H.total_eq]
    have h : (total w:ℝ) ≤ 250000000000 := by exact_mod_cast ht
    linarith only [h]
  have h4 := node_ge_four H.lo
  have h9 : node i+1/1000 ≤ 9 := by
    rw [← node_succ]
    exact (node_mono H.hi).trans (by norm_num [node])
  have hp : 0 < ql (mid i) := by
    have hi := H.lo
    have he := H.hi
    exact lt_of_lt_of_le (by norm_num) (hdiag (mid i) (by unfold mid; omega) (by unfold mid; omega))
  have hmean := (H.price hf).mean_le hm h4 h9 hd (H.square_bound hm hql hqr hp)
    (H.diagonal_bound hql (fun j hj => H.diagonal_ok hdiag j (active_lt hj)))
    (fast_integral H hm hql hk) (H.expense_bound hf)
  rw [H.total_eq] at hmean
  rw [MeanAt, node_succ]
  have hscale : 0 ≤ (node i+1/1000+1)^2-(node i+1)^2 := by linarith only [h4]
  exact hmean.trans (mul_le_mul_of_nonneg_left (compare_sound hcmp) hscale)

end TwoSieve.Grid
