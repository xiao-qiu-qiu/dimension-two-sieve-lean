import Statement
import FiniteSelberg

namespace TwoSieve
open Finset

lemma mem_moduli {P d : Factors} {Y : ℝ} : d ∈ moduli P Y ↔
    d ⊆ P ∧ (∏ p ∈ d, (p : ℝ)) < Y := by simp [moduli]

lemma moduli_down (P : Factors) (hp : ∀ p ∈ P, 1 ≤ p) (R : ℝ) :
    Downward (moduli P R) := by
  intro d hd e he
  obtain ⟨hs, ht⟩ := mem_moduli.mp hd
  refine mem_moduli.mpr ⟨he.trans hs, lt_of_le_of_lt ?_ ht⟩
  exact prod_le_prod_of_subset_of_one_le₀ he (fun _ _ => Nat.cast_nonneg _)
    (fun p h _ => by exact_mod_cast hp p (hs h))

lemma moduli_union (P : Factors) (hp : ∀ p ∈ P, 1 ≤ p) (R : ℝ) (hr : 1 < R)
    (x : Factors) (hx : x ∈ moduli P R) (y : Factors) (hy : y ∈ moduli P R) :
    x ∪ y ∈ moduli P (R ^ 2) := by
  obtain ⟨hxP, hxr⟩ := mem_moduli.mp hx
  obtain ⟨hyP, hyr⟩ := mem_moduli.mp hy
  refine mem_moduli.mpr ⟨union_subset hxP hyP, ?_⟩
  have hi : 1 ≤ ∏ p ∈ x ∩ y, (p : ℝ) := Finset.one_le_prod₀ fun p h => by
    exact_mod_cast hp p (hxP (mem_inter.mp h).1)
  have hn : 0 ≤ ∏ p ∈ x ∪ y, (p : ℝ) := prod_nonneg fun _ _ => Nat.cast_nonneg _
  apply lt_of_le_of_lt ((mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left hi hn))
  rw [prod_union_inter, sq]
  exact (mul_le_mul_of_nonneg_right hxr.le (prod_nonneg fun _ _ => Nat.cast_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_left hyr (zero_lt_one.trans hr))

theorem upper_at_level {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ) (hits : Ω → Factors)
    (hw : ∀ x ∈ s, 0 ≤ w x) (P : Factors) (hp : ∀ p ∈ P, 1 ≤ p)
    (g : ℕ → ℝ) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) (X R : ℝ) (hr : 1 < R) :
    survivors s w hits P ≤ X / normalizer (moduli P R) g +
      remainder (moduli P (R ^ 2)) (fun d => intersectionMass s w hits d - X * density g d) := by
  have h0 : ∅ ∈ moduli P R := mem_moduli.mpr ⟨empty_subset _, by simpa using hr⟩
  have hm := selberg_upper s w (fun x => P ∩ hits x) hw _ _ g X (moduli_down P hp R) h0
    (fun d hd p h => hg p ((mem_moduli.mp hd).1 h)) (moduli_union P hp R hr)
  have eq : mass s w (fun x => P ∩ hits x) ∅ = survivors s w hits P := by
    classical
    simp [mass, survivors, disjoint_iff_inter_eq_empty]
  rw [eq] at hm
  apply hm.trans_eq
  unfold remainder
  refine congrArg (X / normalizer (moduli P R) g + ·) (sum_congr rfl fun d hd => ?_)
  have hs := (mem_moduli.mp hd).1
  have h (x : Ω) : d ⊆ P ∩ hits x ↔ d ⊆ hits x :=
    ⟨fun h => h.trans inter_subset_right, fun h => subset_inter hs h⟩
  simp [intersectionMass, h]

end TwoSieve
