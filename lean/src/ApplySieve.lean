import Statement
import SmallToCover
import MertensTwo
import VLower
import IntervalRemainder

/-! The strict lower sieve gives a uniform count in every translated interval. -/

namespace TwoSieve
open Finset Real
noncomputable section

private def localDensity (p : ℕ) : ℝ := if p = 2 then 1/2 else 2 / (p : ℝ)

private theorem local_balanced : ∃ B : ℝ, 2 ≤ B ∧ ∀ z : ℝ, Balanced B z localDensity := by
  obtain ⟨B, hb⟩ := DimensionTwoSieve.mertens_two
  refine ⟨max 3 B, (by norm_num : (2 : ℝ) ≤ 3).trans (le_max_left _ _), fun z => ⟨?_, ?_⟩⟩
  · intro p hp
    have hprime : p.Prime := (mem_filter.mp hp).2
    obtain ⟨hl, hu⟩ := DimensionTwoSieve.two_density_bounds hprime
    refine ⟨hl, hu.trans (min_le_min ?_ ?_)⟩
    · exact div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
    · exact sub_le_sub_left (one_div_le_one_div_of_le (by norm_num) (le_max_left _ _)) _
  · intro u hu _
    exact (hb u hu).trans (le_max_right _ _)

private def intervalHits (z : ℝ) (bad : ℕ → Finset ℤ) (n : ℤ) : Factors :=
  (primes z).filter fun p => n % (p : ℤ) ∈ bad p

private theorem interval_survivors_eq (z : ℝ) (a : ℤ) (m : ℕ) (bad : ℕ → Finset ℤ) :
    survivors (Ico a (a + m)) (fun _ => 1) (intervalHits z bad) (primes z) =
      ((intervalSurvivors a m z bad).card : ℝ) := by
  classical
  have heq (n : ℤ) : Disjoint (primes z) (intervalHits z bad n) ↔
      ∀ p ∈ primes z, n % (p : ℤ) ∉ bad p := by
    rw [disjoint_left]
    exact ⟨fun h p hp hbad => h hp (mem_filter.mpr ⟨hp, hbad⟩),
      fun h p hp hhit => h p hp (mem_filter.mp hhit).2⟩
  unfold survivors
  simp_rw [heq]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rfl

private theorem full_image (bad : ℕ → Finset ℤ) (hb : FullClasses bad) (p : ℕ) (hp : p.Prime) :
    (bad p).image (· % (p : ℤ)) = bad p := by
  refine (Finset.image_congr (g := id) ?_).trans Finset.image_id
  intro b hb'
  exact Int.emod_eq_of_lt ((hb p hp).2 b hb').1 ((hb p hp).2 b hb').2

private theorem interval_error_eq (z : ℝ) (a : ℤ) (m : ℕ) (bad : ℕ → Finset ℤ)
    (hb : FullClasses bad) (d : Factors) (hd : d ⊆ primes z) :
    intersectionMass (Ico a (a + m)) (fun _ => 1) (intervalHits z bad) d -
      (m : ℝ) * density localDensity d =
    (#{n ∈ Ico a (a + m) | ∀ p ∈ d, ∃ b ∈ bad p, n ≡ b [ZMOD (p : ℤ)]} : ℝ) -
      (m : ℝ) * ∏ p ∈ d, (((bad p).image (· % (p : ℤ))).card : ℝ) / p := by
  have hp (p : ℕ) (h : p ∈ d) : p.Prime := (mem_filter.mp (hd h)).2
  have heq (n : ℤ) : d ⊆ intervalHits z bad n ↔
      ∀ p ∈ d, ∃ b ∈ bad p, n ≡ b [ZMOD (p : ℤ)] := by
    constructor
    · intro h p hpd
      exact ⟨n % (p : ℤ), (mem_filter.mp (h hpd)).2, (Int.emod_emod _ _).symm⟩
    · intro h p hpd
      obtain ⟨b, hb', hmod⟩ := h p hpd
      have hn := (hb p (hp p hpd)).2 b hb'
      rw [Int.ModEq, Int.emod_eq_of_lt hn.1 hn.2] at hmod
      exact mem_filter.mpr ⟨hd hpd, hmod.symm ▸ hb'⟩
  congr 1
  · unfold intersectionMass
    simp_rw [heq]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  · refine congrArg ((m : ℝ) * ·) (prod_congr rfl ?_)
    intro p hpd
    rw [full_image bad hb p (hp p hpd), (hb p (hp p hpd)).1]
    by_cases h2 : p = 2 <;> simp [localDensity, h2]

private theorem interval_budget :
    ∃ C : ℝ, 0 < C ∧ ∀ (z Y : ℝ), 1 ≤ Y → ∀ (a : ℤ) (m : ℕ) (bad : ℕ → Finset ℤ),
      FullClasses bad →
      remainder (moduli (primes z) Y) (fun d =>
        intersectionMass (Ico a (a + m)) (fun _ => 1) (intervalHits z bad) d -
          (m : ℝ) * density localDensity d) ≤ C * Y ^ (1 + 1/1000000 : ℝ) := by
  obtain ⟨C, hC, hc⟩ := interval_remainder (1/1000000) (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro z Y hY a m bad hb
  have hsub (d : Factors) (hd : d ∈ moduli (primes z) Y) : d ⊆ primes z :=
    mem_powerset.mp (mem_filter.mp hd).1
  have hp (d : Factors) (hd : d ∈ moduli (primes z) Y) (p : ℕ) (h : p ∈ d) : p.Prime :=
    (mem_filter.mp (hsub d hd h)).2
  refine le_trans ?_ (hc Y hY _ hp (fun _ hd => (mem_filter.mp hd).2) a m bad ?_)
  · refine sum_le_sum fun d hd => ?_
    dsimp only
    rw [interval_error_eq z a m bad hb d (hsub d hd)]
  · intro d hd p hpd
    rw [(hb p (hp d hd p hpd)).1]
    split <;> decide

private theorem absorb_budget {x C η c M V₀ : ℝ} (hx : 1 ≤ x) (hC : 0 < C)
    (hη : 0 < η) (hc : 0 < c) (hM : x ^ (421/100 : ℝ) ≤ M)
    (hV : c * x ^ (-(1/2000000 : ℝ)) ≤ V₀)
    (hlarge : (C / (η * c)) ^ (1/1000000 : ℝ)⁻¹ ≤ x) :
    C * ((x ^ (1 + 1/1000000 : ℝ)) ^ (421/100 - 1/50000 : ℝ)) ^
      (1 + 1/1000000 : ℝ) ≤ η * (M * V₀) := by
  have hx0 := zero_lt_one.trans_le hx
  have hpow := Real.rpow_le_rpow (by positivity) hlarge (show (0 : ℝ) ≤ 1/1000000 by norm_num)
  rw [Real.rpow_inv_rpow (by positivity) (by norm_num), div_le_iff₀ (by positivity)] at hpow
  let r : ℝ := (1 + 1/1000000) * (421/100 - 1/50000) * (1 + 1/1000000)
  rw [← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le]
  calc
    C * x ^ r ≤ (x ^ (1/1000000 : ℝ) * (η * c)) * x ^ r :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = η * c * x ^ ((1/1000000 : ℝ) + r) := by rw [Real.rpow_add hx0]; ring
    _ ≤ η * c * x ^ ((421/100 : ℝ) + -(1/2000000 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx
        (by unfold r; norm_num)) (by positivity)
    _ = η * (x ^ (421/100 : ℝ) * (c * x ^ (-(1/2000000 : ℝ)))) := by
      rw [Real.rpow_add hx0]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hM hV (by positivity)
      ((by positivity : 0 ≤ x ^ (421/100 : ℝ)).trans hM)) hη.le

/-- The exponent margin covers the CRT remainder and the lower bound for `V`,
uniformly over the starting point and over all normalized classes. -/
theorem small_of_strict (hs : LowerSieve (421/100 - 1/50000) (1/100000)) : SmallLower := by
  obtain ⟨B, hB, hg⟩ := local_balanced
  obtain ⟨Z, η, hη, sieve⟩ := hs B hB (1/200000) (by norm_num)
  obtain ⟨C, hC, budget⟩ := interval_budget
  obtain ⟨c, hc, hv⟩ := DimensionTwoSieve.v_lower B (1/10000000) (by linarith) (by norm_num)
  let H := max (max 2 Z) ((C / (η * c)) ^ (1/1000000 : ℝ)⁻¹)
  have hA : 0 < A := by unfold A; positivity
  have hρ : (0 : ℝ) < 1/100000 - 1/200000 := by norm_num
  refine ⟨(1/100000 - 1/200000) * A * c, by positivity, ⌈H⌉₊, ?_⟩
  intro k hk a bad hb
  let x := (k : ℝ)
  let m := ⌈x ^ (421/100 : ℝ)⌉₊
  let z := x ^ (1 + 1/1000000 : ℝ)
  let Y := z ^ (421/100 - 1/50000 : ℝ)
  have hxH : H ≤ x := (Nat.le_ceil H).trans (Nat.cast_le.mpr hk)
  have hx2 : 2 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hxH)
  have hx : 1 ≤ x := by linarith
  have hx0 := zero_lt_one.trans_le hx
  have hxz : x ≤ z := Real.self_le_rpow_of_one_le hx (by norm_num)
  have hz := hx2.trans hxz
  have hz0 := hx0.trans_le hxz
  have hZ : Z ≤ z := (le_max_right _ _).trans ((le_max_left _ _).trans (hxH.trans hxz))
  have hY : 1 ≤ Y := Real.one_le_rpow (hx.trans hxz) (by norm_num)
  have hm : x ^ (421/100 : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm0 : (0 : ℝ) < m := (by positivity : 0 < x ^ (421/100 : ℝ)).trans_le hm
  have hV : c * x ^ (-(1/2000000 : ℝ)) ≤ V (primes z) localDensity := by
    refine le_trans ?_ (hv z (primes z) localDensity hz0 (fun p hp =>
      ⟨((hg z).1 p hp).1, le_trans ((hg z).1 p hp).2 (min_le_right _ _)⟩) ?_)
    · unfold z
      rw [← Real.rpow_mul hx0.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) hc.le
    · linarith only [(abs_le.mp ((hg z).2 z hz le_rfl)).2]
  have hrem := (budget z Y hY a m bad hb).trans
    (absorb_budget hx hC hη hc hm hV ((le_max_right _ _).trans hxH))
  have h := sieve z hZ localDensity (hg z) ℤ (Ico a (a + m)) (fun _ => 1)
    (intervalHits z bad) m (fun _ _ => zero_le_one) hm0 hrem
  rw [interval_survivors_eq] at h
  apply le_trans _ h
  calc
    _ = (1/100000 - 1/200000) * A * (m : ℝ) * (c * x ^ (-(1/2000000 : ℝ))) := by
      rw [Real.rpow_neg hx0.le]
      dsimp [x, m]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hV (by positivity)

end
end TwoSieve
