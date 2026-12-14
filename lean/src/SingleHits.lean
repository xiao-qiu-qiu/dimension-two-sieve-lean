import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace TwoSieve

open Finset

variable {Ω : Type*}

/-- Group the weighted sample by its complete hit pattern. -/
noncomputable def mass (s : Finset Ω) (w : Ω → ℝ) (hits : Ω → Finset ℕ)
    (pattern : Finset ℕ) : ℝ := ∑ a ∈ s, if hits a = pattern then w a else 0

theorem charge_singletons (s : Finset Ω) (w : Ω → ℝ) (hits : Ω → Finset ℕ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (P : Finset ℕ) (G : Finset ℕ → ℝ) (hG : G ∅ = 1) :
    mass s w hits ∅ + ∑ p ∈ P, G {p} ^ 2 * mass s w hits {p} ≤
      ∑ a ∈ s, w a * G (hits a) ^ 2 := by
  unfold mass
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := P), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a ha => ?_
  by_cases he : hits a = ∅
  · simp [he, hG]
  rw [ite_eq_right he, zero_add]
  by_cases h : ∃ p ∈ P, hits a = {p}
  · obtain ⟨p, hp, eq⟩ := h
    rw [Finset.sum_eq_single_of_mem p hp, eq]
    · simp [mul_comm]
    · intro b _ hb
      simp [eq, Ne.symm hb]
  · push Not at h
    rw [Finset.sum_eq_zero (fun p hp => by simp [h p hp])]
    exact mul_nonneg (hw a ha) (sq_nonneg _)

theorem charge_lower (s : Finset Ω) (w : Ω → ℝ) (hits : Ω → Finset ℕ)
    (hw : ∀ a ∈ s, 0 ≤ w a) (P : Finset ℕ) (G : Finset ℕ → ℝ) (hG : G ∅ = 1)
    (L err φ : ℕ → ℝ) (hL : ∀ p ∈ P, 0 < L p)
    (hlower : ∀ p ∈ P, L p - err p ≤ mass s w hits {p}) :
    mass s w hits ∅ ≤ (∑ a ∈ s, w a * G (hits a) ^ 2) -
      ∑ p ∈ P, (2 * φ p * G {p} - φ p ^ 2 / L p - G {p} ^ 2 * err p) := by
  apply le_sub_iff_add_le.mpr
  refine le_trans (add_le_add_right (Finset.sum_le_sum ?_) _) (charge_singletons s w hits hw P G hG)
  intro p hp
  apply le_trans _ (mul_le_mul_of_nonneg_left (hlower p hp) (sq_nonneg (G {p})))
  have h := hL p hp
  field_simp
  nlinarith [sq_nonneg (L p * G {p} - φ p)]

/-- Scalar elimination after summing the covariance and the linear charge. -/
theorem dual_identity (Q P D J K V : ℝ) (hQ : 0 < Q) :
    1 / Q + (2 * J + 4 * K - 4 * P ^ 2 / Q) -
      (4 * D - 4 * P / Q + 2 * (2 * J + 4 * K - 4 * P ^ 2 / Q) - 2 * V) =
      (1 + 2 * P) ^ 2 / Q - 4 * D - 2 * J - 4 * K + 2 * V := by
  field_simp
  ring

theorem strict_level_loss : Real.log ((421 / 100 : ℝ) / (421 / 100 - 1 / 50000)) / 2 <
    1 / 100000 := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 421 / 100 / (421 / 100 - 1 / 50000) by norm_num)
  linarith

end TwoSieve
