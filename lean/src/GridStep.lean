import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace TwoSieve.Grid

abbrev Bounds := ℕ × ℕ

def Encloses (interval : Bounds) (x : ℝ) : Prop := interval.1 ≤ x ∧ x ≤ interval.2

def up (n d : ℕ) := (n + d - 1) / d

lemma up_spec (n d : ℕ) (hd : 0 < d) : n ≤ up n d * d := by
  have h := Nat.lt_div_mul_add (a := n+d-1) hd
  unfold up
  omega

def debit (bounds : Bounds) (lo hi err den : ℕ) : Bounds :=
  (bounds.1 - up (hi + err) den, bounds.2 - (lo - err) / den)

theorem debit_spec {bounds : Bounds} {x y : ℝ} {lo hi err den : ℕ}
    (hx : Encloses bounds x) (hy : 0 ≤ y) (hle : y ≤ x) (hd : 0 < den)
    (hl : (lo : ℝ) - err ≤ (x - y) * den) (hu : (x - y) * den ≤ (hi : ℝ) + err) :
    Encloses (debit bounds lo hi err den) y := by
  have hpos : (0 : ℝ) < den := by exact_mod_cast hd
  constructor
  · have hu' : x - y ≤ (up (hi + err) den : ℝ) := by
      apply le_of_mul_le_mul_right (hu.trans _) hpos
      exact_mod_cast up_spec (hi+err) den hd
    change ((bounds.1 - up (hi+err) den : ℕ) : ℝ) ≤ y
    rcases le_total (up (hi+err) den) bounds.1 with h | h
    · rw [Nat.cast_sub h]; linarith [hx.1]
    · rwa [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
  · have hl' : (((lo - err) / den : ℕ) : ℝ) ≤ x - y := by
      apply le_of_mul_le_mul_right _ hpos
      have hm : (((lo - err) / den : ℕ) : ℝ) * den ≤ ((lo - err : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (lo-err) den
      refine hm.trans ?_
      rcases le_total err lo with h | h
      · rwa [Nat.cast_sub h]
      · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
        exact mul_nonneg (sub_nonneg.mpr hle) hpos.le
    change y ≤ ((bounds.2 - (lo-err)/den : ℕ) : ℝ)
    have hk : (lo-err)/den ≤ bounds.2 := by
      exact_mod_cast (show (((lo-err)/den : ℕ) : ℝ) ≤ (bounds.2 : ℝ) by linarith [hx.2])
    rw [Nat.cast_sub hk]
    linarith [hx.2]

def weight (i j u v : ℕ) := (i+1)*u*j*j + i*v*(j+1)*(j+1)

def step (i j halfScale : ℕ) (here left right : Bounds) : Bounds :=
  debit here (weight i j left.1 right.1) (weight i j left.2 right.2)
    ((2*i+1)*halfScale) (i*i*(i+1)*(i+1))

theorem step_spec {i j m : ℕ} {here left right : Bounds} {x y u v : ℝ}
    (hi : 0 < i) (hx : Encloses here x) (hu : Encloses left u) (hv : Encloses right v)
    (hy : 0 ≤ y) (hle : y ≤ x)
    (herr : |(x-y) * ((i : ℝ)^2 * ((i : ℝ)+1)^2) -
      (((i : ℝ)+1)*u*(j:ℝ)^2 + i*v*((j:ℝ)+1)^2)| ≤
      (2*(i:ℝ)+1)*m) : Encloses (step i j m here left right) y := by
  have w (a b : ℕ) : (weight i j a b : ℝ) = ((i:ℝ)+1)*(a:ℝ)*(j:ℝ)^2 + i*(b:ℝ)*((j:ℝ)+1)^2 := by
    unfold weight
    push_cast
    ring
  apply debit_spec hx hy hle (by positivity)
  · rw [w]
    push_cast
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu.1
      (show (0 : ℝ) ≤ i + 1 by positivity)) (sq_nonneg (j:ℝ))
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv.1
      (Nat.cast_nonneg (α := ℝ) i)) (sq_nonneg ((j:ℝ)+1))
    linarith only [h₁,h₂,(abs_le.mp herr).1]
  · rw [w]
    push_cast
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu.2
      (show (0 : ℝ) ≤ i + 1 by positivity)) (sq_nonneg (j:ℝ))
    have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv.2
      (Nat.cast_nonneg (α := ℝ) i)) (sq_nonneg ((j:ℝ)+1))
    linarith only [h₁,h₂,(abs_le.mp herr).2]

def ValidTrace (R m n : ℕ) (t : ℕ → Bounds) : Prop :=
  (∀ k ≤ 2*R, t k = (2*m, 2*m)) ∧
  (∀ i, 2*R ≤ i → i < n → t (i+1) = step i (i-2*R) m (t i) (t (i-2*R)) (t (i-2*R+1)))

def CellError (i j m : ℕ) (z : ℕ → ℝ) : Prop :=
  |(z i - z (i+1)) * ((i:ℝ)^2 * ((i:ℝ)+1)^2) -
    (((i:ℝ)+1)*z j*(j:ℝ)^2 + i*z (j+1)*((j:ℝ)+1)^2)| ≤ (2*(i:ℝ)+1)*m

theorem ValidTrace.encloses {R m n : ℕ} {t : ℕ → Bounds}
    (ht : ValidTrace R m n t) (hR : 0 < R) (z : ℕ → ℝ)
    (hz : ∀ k ≤ 2*R, z k = 2*(m:ℝ))
    (hc : ∀ i, 2*R ≤ i → i < n →
      0 ≤ z (i+1) ∧ z (i+1) ≤ z i ∧ CellError i (i-2*R) m z) :
    ∀ k ≤ n, Encloses (t k) (z k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases he : k ≤ 2*R
    · simp [ht.1 k he, hz k he, Encloses]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have hi : 2*R ≤ i := by omega
    obtain ⟨hp, hl, herr⟩ := hc i hi hk
    rw [ht.2 i hi hk]
    exact step_spec (by omega) (ih i (by omega) (by omega))
      (ih (i-2*R) (by omega) (by omega)) (ih (i-2*R+1) (by omega) (by omega)) hp hl herr

end TwoSieve.Grid
