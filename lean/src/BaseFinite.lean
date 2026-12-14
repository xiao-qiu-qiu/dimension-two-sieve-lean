import Concentration

/-! A uniform exponential upper bound on the omitted mass in the finite Selberg model. -/

namespace TwoSieve
open Real Finset DimensionTwoSieve

private theorem exp_cubic {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 2) :
    exp y - 1 ≤ y * (1 + y/2 + y^2/3) := by
  let f := fun x : ℝ => (1 + x + x^2/2 + x^3/3) * exp (-x)
  let d := fun x : ℝ => x^2 * (1/2 - x/3) * exp (-x)
  have hd (x : ℝ) : HasDerivAt f (d x) x := by
    have hid := hasDerivAt_id' x
    have hp := ((hid.const_add 1).add ((hid.pow 2).div_const 2)).add ((hid.pow 3).div_const 3)
    apply (hp.mul hid.neg.exp).congr_deriv
    unfold d
    norm_num
    ring
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hmin : 1 ≤ f y := by
    rcases le_total y (3/2) with h | h
    · have hmono : MonotoneOn f (Set.Icc 0 (3/2)) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc.continuousOn
          (fun x _ => (hd x).hasDerivWithinAt) ?_
        intro x hx
        have hx' := (interior_subset hx).2
        exact mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (exp_pos _).le
      simpa [f] using hmono (show (0 : ℝ) ∈ Set.Icc 0 (3/2) by norm_num)
        (show y ∈ Set.Icc 0 (3/2) from ⟨hy.1, h⟩) hy.1
    · have hanti : AntitoneOn f (Set.Icc (3/2) 2) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc.continuousOn
          (fun x _ => (hd x).hasDerivWithinAt) ?_
        intro x hx
        have hx' := (interior_subset hx).1
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)) (exp_pos _).le
      refine le_trans ?_ (hanti ⟨h, hy.2⟩ (by norm_num) hy.2)
      have he : exp 2 ≤ (2.72 : ℝ)^2 := by
        rw [show (2 : ℝ) = 1+1 by norm_num, exp_add, sq]
        have hu : exp 1 ≤ 2.72 := by linarith [exp_one_lt_d9]
        exact mul_le_mul hu hu (exp_pos _).le (by norm_num)
      unfold f
      rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
      linarith
  unfold f at hmin
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)] at hmin
  linarith

private theorem quadratic_integral :
    (∫ x in (0 : ℝ)..2, 1 + x/2 + x^2/3) = 35/9 := by
  let F := fun x : ℝ => x + x^2/4 + x^3/9
  have hd (x : ℝ) : HasDerivAt F (1 + x/2 + x^2/3) x := by
    have hid := hasDerivAt_id' x
    apply ((hid.add ((hid.pow 2).div_const 4)).add ((hid.pow 3).div_const 9)).congr_deriv
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun x : ℝ => 1 + x/2 + x^2/3) by fun_prop).intervalIntegrable _ _)]
  norm_num [F]

variable {B w : ℝ} {g : ℕ → ℝ}

theorem finite_exponential_moment (hB : 2 ≤ B) (hw : 2 ≤ w) (hg : Balanced B w g) :
    (∏ p ∈ primes w, (1 - g p + g p * exp (2 * log p / log w))) ≤
      exp (70/9 + 16*B/log w) := by
  let P := primes w
  let y := fun p : ℕ => 2 * log p / log w
  let f := fun x : ℝ => 1 + x/2 + x^2/3
  have hl : 0 < log w := log_pos (by linarith)
  have hP (p : ℕ) (hp : p ∈ P) : (2 : ℝ) ≤ p := by exact_mod_cast (Strict.prime_of_mem hp).two_le
  have hy (p : ℕ) (hp : p ∈ P) : y p ∈ Set.Ico (0 : ℝ) 2 := by
    have hpw : (p : ℝ) < w := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hp).1)
    refine ⟨div_nonneg (mul_nonneg (by norm_num) (log_nonneg (by linarith [hP p hp]))) hl.le,
      (div_lt_iff₀ hl).mpr ?_⟩
    exact mul_lt_mul_of_pos_left (log_lt_log (by linarith [hP p hp]) hpw) (by norm_num)
  have hd (u : ℝ) (hu : 2 ≤ u) (huw : u ≤ w) :
      |(∑ p ∈ P with ((p : ℕ) : ℝ) < u, g p * log p) - 2 * log u| ≤ B := by
    have heq : P.filter (fun p : ℕ => (p : ℝ) < u) = primes u := by
      ext p
      simp only [P, primes, mem_filter, mem_range, Nat.lt_ceil]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans_le huw, h.2⟩, h.1⟩⟩
    rw [heq]
    exact hg.2 u hu huw
  have hf : ContDiff ℝ 1 f := by unfold f; fun_prop
  have hD (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 2) : ‖deriv f x‖ ≤ 2 := by
    have hid := hasDerivAt_id' x
    have hdx : HasDerivAt f (1/2 + 2*x/3) x := by
      apply (((hid.div_const 2).const_add 1).add ((hid.pow 2).div_const 3)).congr_deriv
      norm_num
    rw [Real.norm_eq_abs, abs_le]
    rw [hdx.deriv]
    constructor <;> linarith [hx.1, hx.2]
  have hs := weighted_prefix_test_bound P (fun p => g p * y p) y hy hf
    (dimension_two_prefix P g hw hP hd) hD
  have he : (∫ x in (0 : ℝ)..2, f x) = 35/9 := quadratic_integral
  have hm : |f 2| = 10/3 := by norm_num [f]
  rw [he, hm] at hs
  calc
    _ ≤ ∏ p ∈ P, exp (g p * y p * f (y p)) := by
      refine prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
      · obtain ⟨h₁, h₂⟩ := Strict.good hB hg p hp
        exact add_nonneg (sub_nonneg.mpr h₂.le) (mul_nonneg h₁ (exp_pos _).le)
      · have hc : exp (y p) - 1 ≤ y p * f (y p) :=
          exp_cubic ⟨(hy p hp).1, (hy p hp).2.le⟩
        change 1 - g p + g p * exp (y p) ≤ _
        linarith only [mul_le_mul_of_nonneg_left hc (hg.1 p hp).1,
          add_one_le_exp (g p * y p * f (y p))]
    _ ≤ _ := by
      rw [← exp_sum, exp_le_exp]
      have hpos : 0 ≤ B / log w := div_nonneg (by linarith) hl.le
      rw [mul_div_assoc] at hs ⊢
      linarith only [(abs_le.mp hs).2, hpos]

/-- The strict cutoff leaves all atoms at equality in the tail. -/
theorem concentration_exp_tail (hB : 2 ≤ B) (hw : 2 ≤ w) (hg : Balanced B w g) (u : ℝ) :
    1 - concentration (primes w) g w u ≤ exp (70/9 + 16*B/log w) * exp (-u) := by
  let P := primes w
  let y := fun p : ℕ => 2 * log p / log w
  have good := Strict.good hB hg
  have hmass := (bernoulli_moments P g y (fun p h => (good p h).2)).1
  have he := bernoulli_laplace_eq P g y (fun p h => (good p h).2) (-1)
  simp only [neg_neg, one_mul] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (finite_exponential_moment hB hw hg) (exp_pos (-u)).le)
  change 1 - V P g * normalizer (moduli P (w ^ (u / 2))) g ≤
    (∏ p ∈ P, (1 - g p + g p * exp (y p))) * exp (-u)
  nth_rw 1 [← hmass]
  rw [he, normalizer, moduli, mul_sum, sum_filter, ← sum_sub_distrib, sum_mul]
  refine sum_le_sum fun d hd => ?_
  have hs := mem_powerset.mp hd
  have hm : 0 ≤ V P g * density (odds g) d :=
    mul_nonneg (prod_nonneg fun p h => sub_nonneg.mpr (good p h).2.le)
      (density_odds_nonneg g d fun p h => good p (hs h))
  change _ ≤ V P g * density (odds g) d * exp (∑ p ∈ d, y p) * exp (-u)
  rw [mul_assoc (V P g * density (odds g) d), ← exp_add]
  split
  · rw [sub_self]
    exact mul_nonneg hm (exp_pos _).le
  next h =>
    have hl : u ≤ ∑ p ∈ d, y p := le_of_not_gt fun ht => h
      ((log_cutoff d (fun p hp => (Strict.prime_of_mem (hs hp)).one_le)
        w u (by linarith)).mpr ht)
    rw [sub_zero]
    exact le_mul_of_one_le_right hm (one_le_exp_iff.mpr (by linarith))

theorem concentration_exp_tail_uniform (hB : 2 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ w : ℝ, 2 ≤ w → ∀ g : ℕ → ℝ, Balanced B w g → ∀ u : ℝ,
      1 - concentration (primes w) g w u ≤ K * exp (-u) := by
  refine ⟨exp (70/9 + 16*B/log 2), exp_pos _, fun w hw g hg u =>
    (concentration_exp_tail hB hw hg u).trans ?_⟩
  have h0 : 0 ≤ B := by linarith
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hle := log_le_log (by norm_num : (0 : ℝ) < 2) hw
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (add_le_add le_rfl
    (div_le_div_of_nonneg_left (by positivity) hlog hle))) (exp_pos _).le

theorem concentration_exp_tail_large (hB : 2 ≤ B) (hw : 2 ≤ w) (hg : Balanced B w g)
    (hl : 72*B ≤ log w) (u : ℝ) :
    1 - concentration (primes w) g w u ≤ exp 8 * exp (-u) := by
  have hp := log_pos (show 1 < w by linarith)
  refine (concentration_exp_tail hB hw hg u).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (exp_pos _).le)
  rw [← le_sub_iff_add_le', div_le_iff₀ hp]
  linarith

theorem concentration_reciprocal_tail {K u : ℝ} (hK : 0 ≤ K)
    (ht : 1 - concentration (primes w) g w u ≤ K * exp (-u))
    (hs : K * exp (-u) ≤ 1/2) :
    1 / concentration (primes w) g w u - 1 ≤ 2 * K * exp (-u) := by
  have hhalf : 1/2 ≤ concentration (primes w) g w u := by linarith
  have hp : 0 < concentration (primes w) g w u := by linarith
  rw [sub_le_iff_le_add, div_le_iff₀ hp]
  linarith only [ht, mul_le_mul_of_nonneg_left hhalf (mul_nonneg hK (exp_pos (-u)).le)]

end TwoSieve
