import GridCost
import GridFastIntegral
import GridPacked

/-! All inequalities needed for a dual row, with one final cross multiplication. -/

namespace TwoSieve.Grid
open MeasureTheory

def cellOK (ql f w : ℕ → ℕ) (i j : ℕ) : Bool :=
  if w j = 0 then true
  else
    let p := i-j
    decide (0 < j) && decide (w j ≤ 10^10) && decide (4001 ≤ p) &&
      decide (0 < f (p-1)) && decide (f (p-1) ≤ f p) && decide (f p ≤ f (p+1)) &&
      decide (6000000000 ≤ mid j * ql (offset i j))

def comparison (p v t d j k : ℕ) : Bool :=
  decide (p*10^26 + v*10^17 ≤ t*10^26 + 4*d*10^25 + j + 4*k)

def checkAmounts (ql qr f e w : ℕ → ℕ) (i t : ℕ) : Bool :=
  decide (4000 ≤ i) && decide (i < 9000) && decide (0 < ql (mid i)) &&
    Packed.scan (cellOK ql f w i) 0 1000 &&
    decide (total w ≤ 250000000000) && fastValid ql w i &&
    comparison (squareSum ql qr w i) (costSum w e) t (total w)
      (diagonalSum ql w i) (fastTotal ql w i)

def checkTrial (ql qr f e : ℕ → ℕ) (i t : ℕ) : Bool :=
  checkAmounts ql qr f e (trialWeight f e i) i t

private lemma comparison_sound {p v t d j k : ℕ} (h : comparison p v t d j k = true) :
    (p:ℝ)/10^12 - 4*(d/10^13:ℝ) - 2*(j/(2*10^38):ℝ) -
      4*(k/10^38:ℝ) + 2*(v/(2*10^21):ℝ) ≤ (t:ℝ)/10^12 := by
  have hh : (p:ℝ)*10^26 + (v:ℝ)*10^17 ≤ (t:ℝ)*10^26 + 4*(d:ℝ)*10^25 + j + 4*(k:ℝ) := by
    exact_mod_cast of_decide_eq_true h
  linarith only [hh]

variable {ql qr f e w : ℕ → ℕ} {i t : ℕ} {μ : Measure ℝ}

private lemma cell_sound (hi : 4000 ≤ i) (hi' : i < 9000)
    (h : Packed.scan (cellOK ql f w i) 0 1000 = true) :
    RowOK i f w ∧ ∀ j ∈ active w, 6000000000 ≤ mid j * ql (offset i j) := by
  have hc (j : ℕ) (hj : j ∈ active w) := by
    have h' := Packed.certify (start := 0) (stop := 1000) h j (Nat.zero_le _) (active_lt hj)
    have hw := (Finset.mem_filter.mp hj).2.ne'
    simp only [cellOK, ite_eq_right hw, Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h'
  refine ⟨⟨hi, hi', ?_, ?_⟩, fun j hj => (hc j hj).2⟩
  · exact fun j hj => (hc j hj).1.1.1.1.1
  · intro j hj
    obtain ⟨⟨⟨⟨⟨_,hp⟩,hl⟩,hm⟩,hr⟩,_⟩ := hc j hj
    exact ⟨hp,hl,hm,hr⟩

theorem checkTrial_sound (hm : Law μ)
    (hql : ∀ j ≤ 18000, (ql j:ℝ) ≤ q μ (j/2000)*10^12)
    (hqr : ∀ j : ℕ, j ≤ 18000 → q μ (j/2000)*10^12 ≤ (qr j:ℝ))
    (hf : LowerOK f) (hc : checkTrial ql qr f e i t = true) : MeanAt i t := by
  simp only [checkTrial, checkAmounts, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hi,hi'⟩,hp⟩,hscan⟩,hd⟩,hk⟩,hcmp⟩ := hc
  obtain ⟨H,hj⟩ := cell_sound hi hi' hscan
  have hd' : H.trial.D ≤ 1/40 := by
    rw [H.total_eq]
    have h : (total (trialWeight f e i):ℝ) ≤ 250000000000 := by exact_mod_cast hd
    linarith only [h]
  have h4 := node_ge_four hi
  have h9 : node i+1/1000 ≤ 9 := by
    rw [← node_succ]
    exact (node_mono hi').trans (by norm_num [node])
  have hmean := (H.price hf).mean_le hm h4 h9 hd' (H.square_bound hm hql hqr hp)
    (H.diagonal_bound hql hj) (fast_integral H hm hql hk) (H.cost_bound hf (trialWeight_bound f e i))
  rw [H.total_eq] at hmean
  rw [MeanAt, node_succ]
  have hscale : 0 ≤ (node i+1/1000+1)^2-(node i+1)^2 := by linarith only [h4]
  exact hmean.trans (mul_le_mul_of_nonneg_left (comparison_sound hcmp) hscale)

end TwoSieve.Grid
