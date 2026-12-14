import SingleMoment
import SingleHits

namespace TwoSieve
open Finset

private theorem weighted_singleton (I : Finset Factors) (g : ℕ → ℝ) (a : Factors → ℝ) (p : ℕ)
    (hd : Downward I) (h0 : ∅ ∈ I) (hg : ∀ d ∈ I, ∀ r ∈ d, 0 ≤ g r ∧ g r < 1)
    (hp : 0 ≤ g p) (ha : ∑ d ∈ I, a d * density (odds g) d = normalizer I g) :
    g p * indicatorSum I (coeff I g a) {p} =
      g p - (∑ d ∈ I with p ∈ d, a d * density (odds g) d) / normalizer I g := by
  rcases hp.eq_or_lt with hz | hp
  · have hz' : ∀ d ∈ I.filter (fun d => p ∈ d), a d * density (odds g) d = 0 := by
      intro d hi
      have hzero : odds g p = 0 := by simp [odds, ← hz]
      rw [density, prod_eq_zero (mem_filter.mp hi).2 hzero, mul_zero]
    rw [sum_eq_zero hz', ← hz, zero_mul, zero_div, sub_zero]
  have hn := zero_lt_one.trans_le (normalizer_ge_one I g h0 hg)
  rw [selberg_singleton I g a p hd h0 hg hp ha]
  field_simp

private theorem singleton_bound (I : Finset Factors) (g : ℕ → ℝ) (a : Factors → ℝ) (C : ℝ)
    (hd : Downward I) (h0 : ∅ ∈ I) (hg : ∀ d ∈ I, ∀ p ∈ d, 0 ≤ g p ∧ g p < 1)
    (ha : ∑ d ∈ I, a d * density (odds g) d = normalizer I g)
    (hc : ∀ d ∈ I, |a d| ≤ C) (p : ℕ) :
    |indicatorSum I (coeff I g a) {p}| ≤ 1+C := by
  have hC := (abs_nonneg (a ∅)).trans (hc ∅ h0)
  have he : indicatorSum I (coeff I g a) {p} - indicatorSum I (coeff I g a) ∅ =
      if {p} ∈ I then coeff I g a {p} else 0 := by
    unfold indicatorSum
    rw [← sum_sub_distrib, ← sum_ite_eq' I {p} (coeff I g a)]
    refine sum_congr rfl fun d _ => ?_
    by_cases h : d = {p}
    · simp [h]
    simp [subset_singleton_iff, h]
  rw [selberg_normalized I g a h0 hg ha] at he
  rw [sub_eq_iff_eq_add'.mp he]
  refine (abs_add_le _ _).trans (add_le_add (abs_one.le) ?_)
  split
  · exact coeff_bound I g a C hd h0 hg hc _ ‹_›
  · simpa using hC

private theorem one_charge (T g L φ G err S C : ℝ) (hT : 0 ≤ T) (hg : 0 ≤ g) (hL : 0 < L)
    (herr : 0 ≤ err) (hS : T*g*L-err ≤ S) (hG : |G| ≤ 1+C) :
    T * (2 * (g * G) * φ - g * φ^2 / L) - (1+C)^2 * err ≤ G^2 * S := by
  have hsq : G^2 ≤ (1+C)^2 := (sq_le_sq.mpr (hG.trans (le_abs_self _)))
  have hφ : 2 * G * φ - φ^2 / L ≤ G^2 * L := by
    field_simp
    nlinarith only [sq_nonneg (G*L-φ)]
  simp only [div_eq_mul_inv] at hφ ⊢
  linarith only [mul_le_mul_of_nonneg_left hφ (mul_nonneg hT hg),
    mul_le_mul_of_nonneg_right hsq herr, mul_le_mul_of_nonneg_left hS (sq_nonneg G)]

private theorem weighted_cross (I : Finset Factors) (g : ℕ → ℝ) (a M : Factors → ℝ)
    (P : Factors) (φ : ℕ → ℝ) (hd : Downward I) (h0 : ∅ ∈ I)
    (hg : ∀ d ∈ I, ∀ r ∈ d, 0 ≤ g r ∧ g r < 1) (hp : ∀ p ∈ P, 0 ≤ g p)
    (ha : ∑ d ∈ I, a d * density (odds g) d = normalizer I g)
    (hM : ∀ d ∈ I, M d = ∑ p ∈ P, if p ∈ d then φ p else 0) :
    (∑ p ∈ P, (g p * indicatorSum I (coeff I g a) {p}) * φ p) =
      (∑ p ∈ P, g p * φ p) -
      (∑ d ∈ I, M d * (a d * density (odds g) d)) / normalizer I g := by
  calc
    _ = ∑ p ∈ P, (g p * φ p -
        (∑ d ∈ I, (if p ∈ d then φ p else 0) * (a d * density (odds g) d)) /
          normalizer I g) := by
      refine sum_congr rfl fun p hi => ?_
      rw [weighted_singleton I g a p hd h0 hg (hp p hi) ha, sub_mul,
        div_mul_eq_mul_div, sum_mul, sum_filter]
      simp only [ite_mul, zero_mul, mul_comm (φ p)]
    _ = _ := by
      rw [sum_sub_distrib, ← sum_div, sum_comm (s := P) (t := I)]
      congr 2
      refine sum_congr rfl fun d hi => ?_
      rw [hM d hi, sum_mul]

private theorem centered_cross (I : Finset Factors) (g : ℕ → ℝ) (a M : Factors → ℝ)
    (Q Em Em₂ : ℝ) (hn : 0 < normalizer I g)
    (ha : ∀ d ∈ I, a d = 1 - Q * (M d - Em))
    (he : Em = (∑ d ∈ I, M d * density (odds g) d) / normalizer I g)
    (he₂ : Em₂ = (∑ d ∈ I, M d ^ 2 * density (odds g) d) / normalizer I g) :
    (∑ d ∈ I, M d * (a d * density (odds g) d)) / normalizer I g =
      (1+Q*Em)*Em - Q*Em₂ := by
  rw [div_eq_iff hn.ne', sub_mul, mul_assoc (1 + Q*Em), mul_assoc Q,
    (eq_div_iff hn.ne').mp he, (eq_div_iff hn.ne').mp he₂, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun d hi => ?_
  rw [ha d hi]
  ring

private theorem dual_cost (X H Q T Em Em₂ D V : ℝ) (hH : 0 < H) (hQ : 0 < Q)
    (hT : T = X*Q/H) :
    X * ((1 + Q^2 * (Em₂-Em^2))/H) - T * (2*(D - ((1+Q*Em)*Em-Q*Em₂))-V) =
    T * ((1+Q*Em)^2 / Q - Q*Em₂ - 2*D + V) := by
  rw [hT]
  field_simp
  ring

/-- Selberg's centered square, with a separate charge for each exact singleton hit. -/
theorem finite_dual {Ω : Type*} (s : Finset Ω) (w : Ω → ℝ) (hits : Ω → Factors)
    (I D : Finset Factors) (P : Factors) (g φ L err : ℕ → ℝ) (M : Factors → ℝ)
    (Q X T C Em Em₂ : ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hd : Downward I) (h0 : ∅ ∈ I)
    (hg : ∀ d ∈ I, ∀ p ∈ d, 0 ≤ g p ∧ g p < 1) (hp : ∀ p ∈ P, 0 ≤ g p)
    (hy : ∀ d ∈ I, ∀ e ∈ I, d ∪ e ∈ D)
    (hM : ∀ d ∈ I, M d = ∑ p ∈ P, if p ∈ d then φ p else 0)
    (he : Em = (∑ d ∈ I, M d * density (odds g) d) / normalizer I g)
    (he₂ : Em₂ = (∑ d ∈ I, M d ^ 2 * density (odds g) d) / normalizer I g)
    (hQ : 0 < Q) (hX : 0 < X) (hT : T = X * Q / normalizer I g)
    (hc : ∀ d ∈ I, |1 - Q * (M d - Em)| ≤ C)
    (hL : ∀ p ∈ P, 0 < L p) (herr : ∀ p ∈ P, 0 ≤ err p)
    (hs : ∀ p ∈ P, T * g p * L p - err p ≤ mass s w hits {p}) :
    mass s w hits ∅ ≤
      T * ((1 + Q*Em)^2 / Q - Q*Em₂ - 2*(∑ p ∈ P, g p * φ p) +
        ∑ p ∈ P, g p * φ p ^ 2 / L p) +
      C^2 * remainder D (fun d => intersectionMass s w hits d - X * density g d) +
      (1+C)^2 * ∑ p ∈ P, err p := by
  let a := fun d => 1 - Q * (M d - Em)
  let G := indicatorSum I (coeff I g a)
  have hn := zero_lt_one.trans_le (normalizer_ge_one I g h0 hg)
  have ht : 0 ≤ T := hT.symm ▸ (div_pos (mul_pos hX hQ) hn).le
  obtain ⟨ha, hsq⟩ := selberg_centered_moments I g M Q Em h0 hg he
  rw [← he₂] at hsq
  have hu := (abs_le.mp (selberg_moment s w hits I D g a X C hd h0 hg hc hy)).2
  unfold a at hu
  rw [hsq] at hu
  have hg0 := selberg_normalized I g a h0 hg ha
  have hcharge := charge_singletons s w hits hw P G hg0
  have hpoint (p : ℕ) (hi : p ∈ P) :
      T * (2 * ((g p * G {p}) * φ p) - g p * φ p ^ 2 / L p) - (1+C)^2 * err p ≤
        G {p} ^ 2 * mass s w hits {p} := by
    rw [← mul_assoc 2]
    exact one_charge T (g p) (L p) (φ p) (G {p}) (err p) (mass s w hits {p}) C ht
      (hp p hi) (hL p hi) (herr p hi) (hs p hi) (singleton_bound I g a C hd h0 hg ha hc p)
  have hsum := sum_le_sum hpoint
  have hcross := weighted_cross I g a M P φ hd h0 hg hp ha hM
  rw [centered_cross I g a M Q Em Em₂ hn (fun _ _ => rfl) he he₂] at hcross
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, ← mul_sum] at hsum
  unfold G at hsum hcharge
  rw [hcross] at hsum
  rw [← dual_cost X (normalizer I g) Q T Em Em₂ _ _ hn hQ hT]
  unfold a at hsum hcharge
  linarith only [hsum, hcharge, hu]

end TwoSieve
