import Marked
import Admissible

namespace TwoSieve
open Finset Strict

namespace Sample
variable (d : Sample) {B z : ℝ} {p : ℕ}

noncomputable def oneFibre (p : ℕ) : Sample where
  Ω := d.Ω
  s := d.s.filter (fun x => p ∈ d.hits x)
  w := d.w
  hits := fun x => (d.hits x).erase p
  g := fun q => if q = p then 0 else d.g q
  X := d.X * max (d.g p) 0
  hw := fun x hx => d.hw x (mem_filter.mp hx).1
  hX := mul_nonneg d.hX (le_max_right _ _)

theorem oneFibre_sift (hp : p ∈ primes z) :
    (d.oneFibre p).sift z = mass d.s d.w (fun x => primes z ∩ d.hits x) {p} := by
  classical
  unfold sift survivors mass
  simp only [oneFibre, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  have he : primes z ∩ d.hits x = {p} ↔
      p ∈ d.hits x ∧ Disjoint (primes z) ((d.hits x).erase p) := by
    constructor
    · intro h
      have hi : p ∈ primes z ∩ d.hits x := by rw [h]; simp
      refine ⟨(mem_inter.mp hi).2, disjoint_left.mpr fun q hq hq' => ?_⟩
      have hiq : q ∈ primes z ∩ d.hits x := mem_inter.mpr ⟨hq, (mem_erase.mp hq').2⟩
      rw [h] at hiq
      exact (mem_erase.mp hq').1 (mem_singleton.mp hiq)
    · rintro ⟨hx, hdis⟩
      ext q
      rw [mem_inter, mem_singleton]
      exact ⟨fun h => by_contra fun hne =>
        disjoint_left.mp hdis h.1 (mem_erase.mpr ⟨hne, h.2⟩), fun h => h.symm ▸ ⟨hp, hx⟩⟩
  by_cases h₁ : p ∈ d.hits x <;>
    by_cases h₂ : Disjoint (primes z) ((d.hits x).erase p) <;> simp [he, h₁, h₂]

theorem oneFibre_mainTerm (hB : 2 ≤ B) (hg : Balanced B z d.g) (hp : p ∈ primes z) :
    (d.oneFibre p).mainTerm z = d.mainTerm z * odds d.g p := by
  have hg' := good hB hg p hp
  have he : V (primes z) (d.oneFibre p).g = V ((primes z).erase p) d.g := by
    unfold V
    rw [← mul_prod_erase _ _ hp]
    simp only [oneFibre, ite_true, sub_zero, one_mul]
    exact prod_congr rfl fun q hq => by rw [ite_eq_right (mem_erase.mp hq).1]
  have hv : V (primes z) d.g = (1 - d.g p) * V ((primes z).erase p) d.g :=
    (mul_prod_erase _ _ hp).symm
  have hn := sub_pos.mpr hg'.2
  rw [mainTerm, he, mainTerm, hv, odds]
  simp only [oneFibre, max_eq_left hg'.1]
  field_simp

theorem oneFibre_budget (hB : 2 ≤ B) (hg : Balanced B z d.g) (hp : p ∈ primes z) (Y : ℝ) :
    (d.oneFibre p).budget z Y =
      remainder (moduli ((primes z).erase p) Y) (fun e => d.err (insert p e)) := by
  have hzero (e : Factors) (he : p ∈ e) : (d.oneFibre p).err e = 0 := by
    have hm : intersectionMass (d.oneFibre p).s (d.oneFibre p).w (d.oneFibre p).hits e = 0 := by
      refine sum_eq_zero fun x _ => ite_eq_right (fun hs => ?_)
      exact (mem_erase.mp (show p ∈ (d.hits x).erase p from hs he)).1 rfl
    rw [err, hm, density, prod_eq_zero he (by simp [oneFibre]), mul_zero, sub_zero]
  have heq : moduli ((primes z).erase p) Y =
      (moduli (primes z) Y).filter (fun e => p ∉ e) := by
    ext e
    rw [mem_filter, mem_moduli, mem_moduli]
    constructor
    · rintro ⟨hs, ht⟩
      exact ⟨⟨hs.trans (erase_subset _ _), ht⟩, fun h => (mem_erase.mp (hs h)).1 rfl⟩
    · rintro ⟨⟨hs, ht⟩, hn⟩
      exact ⟨fun q h => mem_erase.mpr ⟨fun eq => hn (eq ▸ h), hs h⟩, ht⟩
  rw [budget, remainder, remainder, heq, sum_filter]
  refine sum_congr rfl fun e _ => ?_
  by_cases hn : p ∈ e
  · simp [hn, hzero e hn]
  rw [ite_eq_left hn]
  congr 2
  have hi : intersectionMass (d.oneFibre p).s (d.oneFibre p).w (d.oneFibre p).hits e =
      intersectionMass d.s d.w d.hits (insert p e) := by
    simp only [intersectionMass, oneFibre, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    have hs : e ⊆ (d.hits x).erase p ↔ e ⊆ d.hits x :=
      ⟨fun h => h.trans (erase_subset _ _),
        fun h _ hq => mem_erase.mpr ⟨fun eq => hn (eq ▸ hq), h hq⟩⟩
    simp only [hs, insert_subset_iff, ite_and]
  have he : density (d.oneFibre p).g e = density d.g e := by
    simp only [density, oneFibre]
    exact prod_congr rfl fun q hq => ite_eq_right (show q ≠ p from fun eq => hn (eq ▸ hq))
  rw [err, err, hi, he, density, density, prod_insert hn, ← mul_assoc]
  simp only [oneFibre, max_eq_left (good hB hg p hp).1]

end Sample

theorem Admissible.oneFibre {v L : ℝ} (ha : Admissible (-1) v (-L)) (hL : 0 < L)
    (B : ℝ) (hB : 2 ≤ B) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ Z : ℝ, ∀ z : ℝ, Z ≤ z → ∀ d : Sample, Balanced B z d.g →
      ∀ p ∈ primes z, d.mainTerm z * d.g p * (L-ε) - K * (d.oneFibre p).budget z (z^v) ≤
        mass d.s d.w (fun x => primes z ∩ d.hits x) {p} := by
  let η := min ε (L/2)
  obtain ⟨K, hK, Z, hZ⟩ := ha (2*B) (by linarith) η (lt_min hε (half_pos hL))
  refine ⟨K, hK, Z, fun z hz d hg p hp => ?_⟩
  have hf := hZ z hz (d.oneFibre p) (hg.erase hB p)
  rw [d.oneFibre_sift hp, d.oneFibre_mainTerm hB hg hp] at hf
  have hg' := good hB hg p hp
  have hle : d.g p ≤ odds d.g p := by
    rw [odds, le_div_iff₀ (sub_pos.mpr hg'.2)]
    nlinarith [sq_nonneg (d.g p)]
  have hm := d.mainTerm_nonneg hB hg
  have hcmp : d.mainTerm z * d.g p * (L-ε) ≤ d.mainTerm z * odds d.g p * (L-η) := by
    refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (min_le_left ε (L/2)) L)
      (mul_nonneg hm hg'.1)) ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hm)
      (sub_nonneg.mpr ((min_le_right _ _).trans (by linarith)))
  linarith only [hcmp, hf]

end TwoSieve
