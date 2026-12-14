import GridPropagation
import TrialMean

/-! A trial on the mesh and the two affine lower bounds at each nonzero weight. -/

namespace TwoSieve.Grid
open Finset

def active (w : ℕ → ℕ) := (range 1000).filter fun j => 0 < w j

structure RowOK (i : ℕ) (f w : ℕ → ℕ) : Prop where
  lo : 4000 ≤ i
  hi : i < 9000
  weight : ∀ j ∈ active w, 0 < j ∧ w j ≤ 10^10
  prices : ∀ j ∈ active w, 4001 ≤ i-j ∧
    0 < f (i-j-1) ∧ f (i-j-1) ≤ f (i-j) ∧ f (i-j) ≤ f (i-j+1)

noncomputable section
variable {f w : ℕ → ℕ} {i j : ℕ}

lemma active_lt (hj : j ∈ active w) : j < 1000 :=
  mem_range.mp (mem_filter.mp hj).1

lemma node_succ (i : ℕ) : node (i+1) = node i + 1/1000 := by
  linarith only [node_step i]

lemma node_sub (h : j ≤ i) : node (i-j) = node i - node j := by
  unfold node
  rw [Nat.cast_sub h]
  ring

lemma node_ge_four (hi : 4000 ≤ i) : 4 ≤ node i :=
  le_trans (by norm_num [node] : (4 : ℝ) ≤ node 4000) (node_mono hi)

def RowOK.trial (H : RowOK i f w) : Trial where
  s := active w
  a := node
  b j := node (j+1)
  x j := (w j:ℝ)/10^10
  δ := 1/1000
  hδ := by norm_num
  bounds j hj := by
    have hj' := active_lt hj
    refine ⟨?_, node_lt_next j, (node_mono hj').trans (by norm_num [node])⟩
    simpa [node] using node_mono (show 1 ≤ j from (H.weight j hj).1)
  disj := by
    intro a _ b _ hab
    apply Set.disjoint_left.mpr
    intro t ht ht'
    rcases lt_or_gt_of_ne hab with h | h
    · exact (not_lt.mpr ((node_mono h).trans ht'.1)) ht.2
    · exact (not_lt.mpr ((node_mono h).trans ht.1)) ht'.2
  hx j hj := by
    refine ⟨by positivity, (div_le_one (by norm_num)).mpr ?_⟩
    exact_mod_cast (H.weight j hj).2

private lemma affine {p : ℕ} (hf : LowerOK f)
    (hp : 4000 ≤ p) (hp' : p+1 ≤ 30000)
    (hl : 0 < f p) (hlr : f p ≤ f (p+1))
    {y : ℝ} (hy : y ∈ Set.Icc (node p) (node (p+1))) :
    ((node (p+1)-y)*((f p:ℝ)/10^12)+(y-node p)*((f (p+1):ℝ)/10^12)) /
      (node (p+1)-node p) ≤ lower y := by
  exact lower_cell_point (lt_of_lt_of_le (by norm_num) (node_ge_four hp))
    (node_lt_next p) ((node_mono hp').trans (by norm_num [node]))
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hlr) (by norm_num))
    (hf p hp (by omega) hl) (hf (p+1) (by omega) hp' (hl.trans_le hlr)) hy

private lemma affine_three {p : ℕ} (hf : LowerOK f)
    (hp : 4001 ≤ p) (hp' : p < 30000)
    (hl : 0 < f (p-1)) (hlm : f (p-1) ≤ f p) (hmr : f p ≤ f (p+1))
    {y : ℝ} (hy : y ∈ Set.Icc (node p-1/1000) (node p+1/1000)) :
    lin3 (1/1000) ((f (p-1):ℝ)/10^12) ((f p:ℝ)/10^12) ((f (p+1):ℝ)/10^12)
      (y-node p) ≤ lower y := by
  have hpm : p-1+1 = p := by omega
  have hm : node (p-1) = node p-1/1000 := by
    have h := node_step (p-1)
    rw [hpm] at h
    linarith
  unfold lin3
  rcases le_total y (node p) with h | h
  · rw [max_eq_left (by linarith : 0 ≤ -(y-node p)), max_eq_right (sub_nonpos.mpr h)]
    have hcell := affine (p := p-1) hf (by omega) (by omega) hl
      (by rwa [hpm]) (y := y) (by rw [hm, hpm]; exact ⟨hy.1,h⟩)
    rw [hpm, hm] at hcell
    refine le_trans (le_of_eq ?_) hcell
    rw [sub_sub_cancel]
    ring
  · rw [max_eq_right (by linarith : -(y-node p) ≤ 0), max_eq_left (sub_nonneg.mpr h)]
    have hcell := affine hf (by omega : 4000 ≤ p) hp' (hl.trans_le hlm) hmr
      (y := y) (by rw [node_succ]; exact ⟨h,hy.2⟩)
    rw [node_step, node_succ] at hcell
    exact le_trans (le_of_eq (by ring)) hcell

def RowOK.price (H : RowOK i f w) (hf : LowerOK f) :
    Trial.Prices H.trial (node i) (1/1000) where
  l j := (f (i-j-1):ℝ)/10^12
  m j := (f (i-j):ℝ)/10^12
  r j := (f (i-j+1):ℝ)/10^12
  step := by norm_num
  width j _ := node_succ j
  increasing j hj := by
    obtain ⟨_,hl,hm,hr⟩ := H.prices j hj
    exact ⟨by positivity, div_le_div_of_nonneg_right (Nat.cast_le.mpr hm) (by norm_num),
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hr) (by norm_num)⟩
  valid j hj y hy := by
    obtain ⟨hp,hl,hm,hr⟩ := H.prices j hj
    have hi := H.hi
    change y ∈ Set.Icc (node i-node j-1/1000) (node i-node j+1/1000) at hy
    have hs := node_sub (by omega : j ≤ i)
    rw [← hs] at hy
    change lin3 _ _ _ _ (y-(node i-node j)) ≤ _
    rw [← hs]
    exact affine_three hf hp (by omega) hl hm hr hy

end
end TwoSieve.Grid
