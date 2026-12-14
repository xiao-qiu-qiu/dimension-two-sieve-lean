import Markov
import GammaBound

/-! Lowering the level by removing a short final band of primes. -/

namespace TwoSieve
open Finset Real
noncomputable section
namespace Strict

def band (z u : ℝ) : Factors := (primes z).filter (⌈u⌉₊ ≤ ·)

variable {z u B : ℝ} {g : ℕ → ℝ}

lemma prime_of_mem {p : ℕ} (hp : p ∈ primes z) : p.Prime := (mem_filter.mp hp).2

lemma lower_part (hu : u ≤ z) : earlier (primes z) ⌈u⌉₊ = primes u := by
  ext p
  simp only [earlier, primes, mem_filter, mem_range, Nat.lt_ceil]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans_le hu, h.2⟩, h.1⟩⟩

lemma prime_subset (hu : u ≤ z) : primes u ⊆ primes z := by
  rw [← lower_part hu]
  exact filter_subset _ _

lemma band_lower {p : ℕ} (hp : p ∈ band z u) : u ≤ p :=
  Nat.ceil_le.mp (mem_filter.mp hp).2

lemma good (hB : 2 ≤ B) (hg : Balanced B z g) (p : ℕ) (hp : p ∈ primes z) :
    0 ≤ g p ∧ g p < 1 := by
  have hB0 : 0 < B := by linarith
  exact ⟨(hg.1 p hp).1, ((hg.1 p hp).2.trans (min_le_right _ _)).trans_lt
    (sub_lt_self _ (by positivity))⟩

lemma band_sum (hg : Balanced B z g) (h2 : 2 ≤ u) (hu : u ≤ z) {r : ℝ}
    (hr : 2 * log z - 2 * log u + 2 * B ≤ r * log u) :
    ∑ p ∈ band z u, g p ≤ r := by
  have he := sum_filter_add_sum_filter_not (primes z) (· < ⌈u⌉₊) (fun p => g p * log p)
  simp only [not_lt] at he
  change (∑ p ∈ earlier (primes z) ⌈u⌉₊, g p * log p) + (∑ p ∈ band z u, g p * log p) = _ at he
  rw [lower_part hu] at he
  apply le_of_mul_le_mul_right _ (log_pos (show 1 < u by linarith))
  rw [sum_mul]
  refine (sum_le_sum (s := band z u) (g := fun p => g p * log p)
    (fun p hp => mul_le_mul_of_nonneg_left (log_le_log (by linarith) (band_lower hp))
      (hg.1 p (mem_filter.mp hp).1).1)).trans ?_
  linarith only [he, hr, (abs_le.mp (hg.2 z (h2.trans hu) le_rfl)).2,
    (abs_le.mp (hg.2 u h2 hu)).1]

lemma split_V (hu : u ≤ z) : V (primes z) g = V (primes u) g * V (band z u) g := by
  have he := prod_filter_mul_prod_filter_not (primes z) (· < ⌈u⌉₊) (fun p => 1 - g p)
  simp only [not_lt] at he
  rw [← lower_part hu]
  exact he.symm

lemma v_mono (hu : u ≤ z) (hB : 2 ≤ B) (hg : Balanced B z g) :
    V (primes z) g ≤ V (primes u) g := by
  rw [split_V hu]
  apply mul_le_of_le_one_right
  · exact prod_nonneg fun p hp => sub_nonneg.mpr (good hB hg p (prime_subset hu hp)).2.le
  · apply prod_le_one₀
    · exact fun p hp => sub_nonneg.mpr (good hB hg p (mem_filter.mp hp).1).2.le
    · exact fun p hp => sub_le_self _ (hg.1 p (mem_filter.mp hp).1).1

private lemma factor_log {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/10) :
    -(10/9) * t ≤ log (1 - t) := by
  have h0 : 0 < 1 - t := by linarith
  have hle : (1 - t)⁻¹ ≤ 10/9 := by rw [← one_div, div_le_iff₀ h0]; linarith
  have hid : (1 - t)⁻¹ - 1 = (1 - t)⁻¹ * t := by field_simp; ring
  linarith only [one_sub_inv_le_log_of_pos h0, hid, mul_le_mul_of_nonneg_right hle ht]

lemma band_V (hg : Balanced B z g) (hB : 2 ≤ B) (hcut : 10 * B ≤ u)
    (hsum : ∑ p ∈ band z u, g p ≤ 134/100) : 1/5 ≤ V (band z u) g := by
  have hpos (p : ℕ) (hp : p ∈ band z u) := sub_pos.mpr (good hB hg p (mem_filter.mp hp).1).2
  have hsumlog : ∑ p ∈ band z u, -(10/9) * g p ≤ ∑ p ∈ band z u, log (1 - g p) := by
    refine sum_le_sum fun p hp => factor_log (hg.1 p (mem_filter.mp hp).1).1 ?_
    have hle := hcut.trans (band_lower hp)
    refine ((hg.1 p (mem_filter.mp hp).1).2.trans (min_le_left _ _)).trans ?_
    rw [div_le_iff₀ (show (0 : ℝ) < p by linarith)]
    linarith
  have h5 : (3 : ℝ)/2 ≤ log 5 := by
    have h := Real.sum_range_le_log_div (x := 2/3) (by norm_num) (by norm_num) 2
    norm_num [Finset.sum_range_succ] at h
    linarith only [h]
  rw [← mul_sum] at hsumlog
  unfold V
  rw [← Real.log_le_log_iff (by norm_num) (prod_pos hpos), log_div (by norm_num) (by norm_num),
    log_one, log_prod (fun p hp => (hpos p hp).ne')]
  linarith only [h5, hsumlog, hsum]

lemma lower_A : 24 ≤ A := by
  have h := DimensionTwoSieve.normalization_bounds.2
  rw [neg_mul, Real.exp_neg, ← one_div] at h
  unfold A
  have he := Real.exp_pos (2 * Real.eulerMascheroniConstant)
  field_simp at h
  linarith

lemma normalizer_bound (hB : 2 ≤ B) (hg : Balanced B z g)
    (hlog : 10000000 * B ≤ log z) (hcut : 10 * B ≤ u) (hu : u ≤ z)
    (hlu : log u = 3/5 * log z) {R : ℝ} (hR : 1 < R) (hlR : log R = 8/5 * log z) :
    1 ≤ 21 * V (primes z) g * normalizer (moduli (primes u) R) g := by
  have h2 : 2 ≤ u := by linarith
  have hsum : ∑ p ∈ band z u, g p ≤ 134/100 :=
    band_sum hg h2 hu (by linarith only [hlu, hlog, hB])
  have hv := band_V hg hB hcut hsum
  have hmk := markov_lower (primes u) g (fun _ hp => (prime_of_mem hp).one_le)
    (fun p hp => good hB hg p (prime_subset hu hp)) R hR
  have hfrac : (∑ p ∈ primes u, g p * log p) / log R ≤ 76/100 := by
    rw [div_le_iff₀ (log_pos hR)]
    linarith only [hlog, hB, hlu, hlR, (abs_le.mp (hg.2 u h2 hu)).2]
  have hm : 24/100 ≤ V (primes u) g * normalizer (moduli (primes u) R) g := by
    linarith only [hmk, hfrac]
  rw [split_V hu]
  have h := mul_le_mul hv hm (by norm_num) ((by norm_num : (0 : ℝ) ≤ 1/5).trans hv)
  linarith only [h]

lemma error_mono {P Q : Factors} (hpq : P ⊆ Q) (Y : ℝ) (r : Factors → ℝ) :
    remainder (moduli P Y) r ≤ remainder (moduli Q Y) r := by
  unfold remainder
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro d hd
  obtain ⟨hs, hl⟩ := mem_moduli.mp hd
  exact mem_moduli.mpr ⟨hs.trans hpq, hl⟩

variable {Ω : Type} {s : Finset Ω} {w : Ω → ℝ} {hits : Ω → Factors} {X : ℝ}

lemma fibre_upper (hw : ∀ x ∈ s, 0 ≤ w x) (hX : 0 < X) (hB : 2 ≤ B)
    (hg : Balanced B z g) {R : ℝ} (hR : 1 < R) (hu : u ≤ z)
    (hn : 1 ≤ 21 * V (primes z) g * normalizer (moduli (primes u) R) g)
    (p : ℕ) (hp : p ∈ primes z) (hup : u ≤ p) :
    survivors (s.filter (fun x => p ∈ hits x)) w hits (earlier (primes z) p) ≤
      21 * X * V (primes z) g * g p + remainder (moduli (primes u) (R^2))
        (fun d => intersectionMass s w hits (insert p d) - X * density g (insert p d)) := by
  classical
  have hpq : primes u ⊆ earlier (primes z) p := by
    intro q hq
    exact mem_filter.mpr ⟨prime_subset hu hq, lt_of_lt_of_le (mem_range.mp (mem_filter.mp hq).1)
      (Nat.ceil_le.mpr hup)⟩
  have hgood (q : ℕ) (hq : q ∈ primes u) := good hB hg q (prime_subset hu hq)
  have hsel := upper_at_level (s.filter (fun x => p ∈ hits x)) w hits
    (fun x hx => hw x (mem_filter.mp hx).1) (primes u) (fun _ h => (prime_of_mem h).one_le)
    g hgood (X * g p) R hR
  apply le_trans _ (hsel.trans (add_le_add ?_ (le_of_eq ?_)))
  · unfold survivors
    refine sum_le_sum fun x hx => ?_
    have hnw := hw x (mem_filter.mp hx).1
    by_cases hd : Disjoint (earlier (primes z) p) (hits x)
    · rw [ite_eq_left hd, ite_eq_left (hd.mono_left hpq)]
    · rw [ite_eq_right hd]
      split <;> simp [hnw]
  · have hnorm := normalizer_ge_one (moduli (primes u) R) g
      (mem_moduli.mpr ⟨empty_subset _, by simpa using hR⟩)
      (fun d hd q hq => hgood q ((mem_moduli.mp hd).1 hq))
    rw [div_le_iff₀ (zero_lt_one.trans_le hnorm)]
    have hxp := mul_nonneg hX.le (good hB hg p hp).1
    linarith only [mul_le_mul_of_nonneg_left hn hxp]
  · unfold remainder
    refine sum_congr rfl fun d hd => ?_
    have hpd : p ∉ d := fun h => (mem_filter.mp (hpq ((mem_moduli.mp hd).1 h))).2.false
    have he : intersectionMass (s.filter (fun x => p ∈ hits x)) w hits d =
        intersectionMass s w hits (insert p d) := by
      unfold intersectionMass
      rw [sum_filter]
      exact sum_congr rfl fun x _ => by simp [insert_subset_iff, ite_and]
    dsimp only
    rw [he, density, density, prod_insert hpd, mul_assoc]

lemma transfer (hw : ∀ x ∈ s, 0 ≤ w x) (hX : 0 < X) (hB : 2 ≤ B)
    (hg : Balanced B z g) {R y Y : ℝ} (hR : 1 < R) (huy : u ≤ y) (hy : y ≤ z)
    (hlevel : z * R ^ 2 ≤ Y)
    (hn : 1 ≤ 21 * V (primes z) g * normalizer (moduli (primes u) R) g)
    (hs : ∑ p ∈ band z y, g p ≤ 1/100000)
    (he : remainder (moduli (primes z) Y) (fun d => intersectionMass s w hits d -
      X * density g d) ≤ 1/1000000 * (X * V (primes z) g)) :
    survivors s w hits (primes y) - 211/1000000 * (X * V (primes z) g) ≤
      survivors s w hits (primes z) := by
  let F := fun _ : ℕ => moduli (primes u) (R^2)
  let r := fun d => intersectionMass s w hits d - X * density g d
  have hu := huy.trans hy
  have hlt (p : ℕ) (hp : p ∈ band z y) (d : Factors) (hd : d ∈ F p) (q : ℕ) (hq : q ∈ d) :
      q < p := by
    have hqu := (mem_moduli.mp hd).1 hq
    exact (mem_range.mp (mem_filter.mp hqu).1).trans_le (Nat.ceil_le.mpr (huy.trans (band_lower hp)))
  have hin (p : ℕ) (hp : p ∈ band z y) (d : Factors) (hd : d ∈ F p) :
      insert p d ∈ moduli (primes z) Y := by
    have hpz := (mem_filter.mp hp).1
    obtain ⟨hsub, hdR⟩ := mem_moduli.mp hd
    refine mem_moduli.mpr ⟨insert_subset_iff.mpr ⟨hpz, hsub.trans (prime_subset hu)⟩, ?_⟩
    rw [prod_insert (fun h => (hlt p hp d hd p h).false)]
    have hp0 := Nat.cast_pos (α := ℝ) |>.mpr (prime_of_mem hpz).pos
    have hpz' := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hpz).1)
    exact (mul_lt_mul_of_pos_left hdR hp0).trans_le
      ((mul_le_mul_of_nonneg_right hpz'.le (sq_nonneg _)).trans hlevel)
  have hbudget := (fibre_budget (band z y) F _ r hlt hin).trans he
  have hf := sum_le_sum (s := band z y) (fun p hp =>
    fibre_upper (hits := hits) hw hX hB hg hR hu hn p (mem_filter.mp hp).1
      (huy.trans (band_lower hp)))
  rw [sum_add_distrib, ← mul_sum] at hf
  have hV : 0 ≤ V (primes z) g := prod_nonneg fun p hp => sub_nonneg.mpr (good hB hg p hp).2.le
  have htransfer := first_hit_transfer s w hits (primes z) ⌈y⌉₊
  rw [lower_part hy] at htransfer
  rw [htransfer]
  unfold F r at hbudget
  unfold band at hf hbudget hs
  linarith only [hf, hbudget, mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 21 * X * V (primes z) g by positivity), mul_nonneg hX.le hV]

end Strict

open Strict

/-- At the slightly shorter level, sift up to `y`, then control the first prime in
`[y,z)` by an upper sieve using only the primes below `u = z^(3/5)`. -/
theorem strict_of_main (hmain : LowerSieve (421/100) (1/50000)) :
    LowerSieve (421/100 - 1/50000) (1/100000) := by
  intro B hB ε hε
  obtain ⟨Z, η, hη, H⟩ := hmain B hB (1/1000000) (by norm_num)
  refine ⟨exp (10000000 * B + 2 * max Z 0), min η (1/1000000),
    lt_min hη (by norm_num), ?_⟩
  intro z hz g hg Ω s w hits X hw hX he
  have hz0 := (exp_pos _).trans_le hz
  have hl := (Real.log_le_log (exp_pos _) hz)
  rw [Real.log_exp] at hl
  have hlz : 10000000 * B ≤ log z := by linarith [le_max_right Z 0]
  have hz1 : 1 < z := by linarith [Real.log_le_sub_one_of_pos hz0]
  let y := z ^ (210499/210500 : ℝ)
  let u := z ^ (3/5 : ℝ)
  let R := z ^ (8/5 : ℝ)
  let Y := z ^ (421/100 - 1/50000 : ℝ)
  have hy0 : 0 < y := Real.rpow_pos_of_pos hz0 _
  have hu0 : 0 < u := Real.rpow_pos_of_pos hz0 _
  have hly : log y = 210499/210500 * log z := log_rpow hz0 _
  have hlu : log u = 3/5 * log z := log_rpow hz0 _
  have hlR : log R = 8/5 * log z := log_rpow hz0 _
  have hR : 1 < R := Real.one_lt_rpow hz1 (by norm_num)
  have hy : y ≤ z := Real.rpow_le_self_of_one_le hz1.le (by norm_num)
  have huy : u ≤ y := Real.rpow_le_rpow_of_exponent_le hz1.le (by norm_num)
  have hcut : 10 * B ≤ u := by linarith only [hlz, hB, hlu, log_le_sub_one_of_pos hu0]
  have hy2 : 2 ≤ y := by linarith only [hcut, huy, hB]
  have hZ : Z ≤ y := by
    linarith only [hl, le_max_left Z 0, le_max_right Z 0, hB, hly, log_le_sub_one_of_pos hy0]
  have hlevel : z * R ^ 2 ≤ Y := by
    unfold R Y
    rw [← Real.rpow_mul_natCast hz0.le, ← Real.rpow_one z, Real.rpow_one]
    calc
      _ = z ^ (1 + 8/5 * (2 : ℕ) : ℝ) := by rw [Real.rpow_add hz0, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hz1.le (by norm_num)
  have hY : y ^ (421/100 : ℝ) = Y := by
    unfold y Y
    rw [← Real.rpow_mul hz0.le]
    congr 1
    norm_num
  have hn := normalizer_bound hB hg hlz hcut (huy.trans hy) hlu hR hlR
  have hs : ∑ p ∈ band z y, g p ≤ 1/100000 :=
    band_sum hg hy2 hy (by linarith only [hlz, hly, hB])
  have hV : 0 ≤ V (primes z) g := prod_nonneg fun p hp => sub_nonneg.mpr (good hB hg p hp).2.le
  have hxv := mul_nonneg hX.le hV
  have hVy := v_mono hy hB hg
  have hyg : Balanced B y g := ⟨fun p hp => hg.1 p (prime_subset hy hp),
    fun t ht hty => hg.2 t ht (hty.trans hy)⟩
  have he' := he.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hxv)
  have htrans := transfer (hits := hits) hw hX hB hg hR huy hy hlevel hn hs he'
  have hsmall := H y hZ g hyg Ω s w hits X hw hX (by
    rw [hY]
    refine (error_mono (prime_subset hy) Y _).trans (he.trans ?_)
    exact mul_le_mul (min_le_left _ _) (mul_le_mul_of_nonneg_left hVy hX.le) hxv hη.le)
  have hA := lower_A
  have hA0 : 0 < A := by linarith
  have hmon := mul_le_mul_of_nonneg_left hVy
    (show 0 ≤ (1/50000 - 1/1000000) * A * X by positivity)
  linarith only [hsmall, htrans, hmon, mul_le_mul_of_nonneg_right hA hxv,
    mul_nonneg (mul_nonneg hε.le hA0.le) hxv, hxv]

end
end TwoSieve
