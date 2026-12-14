import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
The first numerical input of TwoSieve.tex, § Certified initial values.
The logarithmic step and rounded harmonic sums follow the approach of
`Conjectures/Cuts/Task2c7def84245df769f4865821.lean` (GammaCert).
-/

open Filter Real
open scoped Topology

namespace DimensionTwoSieve

private noncomputable def corrected (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - log n - (1/2)/n + (1/12) * (1/(n : ℝ))^2

private noncomputable def lower (n : ℕ) : ℝ :=
  corrected n - (1/120) * (1/(n : ℝ))^4

set_option maxHeartbeats 800000 in
private theorem log_step (x : ℝ) (hx : 0 < x) :
    let center := (1/2)/x + (1/2)/(x+1) + (1/12)*((1/(x+1))^2-(1/x)^2)
    center ≤ log (x+1) - log x ∧
    log (x+1) - log x ≤ center - (1/120)*((1/(x+1))^4-(1/x)^4) := by
  let t := 1/(2*x+1)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hs : t < 1 := (div_lt_one (by positivity : 0 < 2*x+1)).2 (by linarith)
  have hid : (1+t)/(1-t) = (x+1)/x := by dsimp [t]; field_simp; ring
  rw [← log_div (by positivity) hx.ne']
  constructor
  · have h := sum_range_le_log_div ht hs 2
    rw [hid] at h
    norm_num [Finset.sum_range_succ] at h
    refine le_trans (b := 2*(t+t^3/3)) ?_ (by linarith only [h])
    dsimp [t]
    apply sub_nonneg.mp
    field_simp
    ring_nf
    positivity
  · have h := log_div_le_sum_range_add ht hs 4
    have htail : t^9/(1-t^2) = 1/((2*x+1)^7*(4*x*(x+1))) := by
      apply (div_eq_div_iff (by nlinarith : 1-t^2 ≠ 0) (by positivity)).2
      dsimp [t]
      field_simp
      ring
    rw [hid] at h
    norm_num [Finset.sum_range_succ] at h
    rw [htail] at h
    refine le_trans (b := 2*(t+t^3/3+t^5/5+t^7/7+1/((2*x+1)^7*(4*x*(x+1)))))
      (by linarith only [h]) ?_
    dsimp [t]
    apply sub_nonneg.mp
    field_simp
    ring_nf
    positivity

private theorem gamma_sandwich (n : ℕ) (hn : 0 < n) :
    lower n ≤ eulerMascheroniConstant ∧ eulerMascheroniConstant ≤ corrected n := by
  have hinv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hu : Tendsto corrected atTop (𝓝 eulerMascheroniConstant) := by
    unfold corrected
    simpa using (tendsto_harmonic_sub_log.sub
      (tendsto_const_div_atTop_nhds_zero_nat (1/2 : ℝ))).add ((hinv.pow 2).const_mul (1/12 : ℝ))
  have hl : Tendsto lower atTop (𝓝 eulerMascheroniConstant) := by
    unfold lower
    simpa using hu.sub ((hinv.pow 4).const_mul (1/120 : ℝ))
  have hstep (k : ℕ) (hk : 0 < k) : lower k ≤ lower (k+1) ∧ corrected (k+1) ≤ corrected k := by
    obtain ⟨h₁, h₂⟩ := log_step k (by exact_mod_cast hk)
    simp only [lower, corrected, harmonic_succ]
    push_cast
    simp only [div_eq_mul_inv, one_mul] at h₁ h₂ ⊢
    constructor <;> linarith only [h₁, h₂]
  have limits : ∀ᶠ k in atTop, lower n ≤ lower k ∧ corrected k ≤ corrected n := by
    filter_upwards [eventually_ge_atTop n] with k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨le_rfl, le_rfl⟩
    | succ k hk ih =>
      obtain ⟨h₁, h₂⟩ := hstep k (hn.trans_le hk)
      exact ⟨ih.1.trans h₁, h₂.trans ih.2⟩
  exact ⟨ge_of_tendsto hl (limits.mono fun _ h => h.1),
    le_of_tendsto hu (limits.mono fun _ h => h.2)⟩

private def roundedSum : ℕ → ℕ
  | 0 => 0
  | n+1 => roundedSum n + 10^21 / (n+1)

private theorem harmonic_rounded (n : ℕ) :
    (roundedSum n : ℝ) ≤ (10^21 : ℝ) * (harmonic n : ℝ) ∧
    (10^21 : ℝ) * (harmonic n : ℝ) ≤ (roundedSum n : ℝ) + n := by
  induction n with
  | zero => simp [roundedSum, harmonic_zero]
  | succ n ih =>
    let q : ℕ := 10^21 / (n+1)
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have hleft : (q : ℝ) ≤ (10^21 : ℝ) / (n+1) := by
      rw [le_div_iff₀ hn]
      exact_mod_cast Nat.div_mul_le_self (10^21) (n+1)
    have hright : (10^21 : ℝ) / (n+1) ≤ (q : ℝ) + 1 := by
      rw [div_le_iff₀ hn, mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ (10^21) (Nat.succ_pos n)).le
    change (↑(roundedSum n + q) : ℝ) ≤ _ ∧ _ ≤ (↑(roundedSum n + q) : ℝ) + _
    simp only [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add,
      Nat.cast_one, mul_add, ← div_eq_mul_inv]
    constructor <;> linarith only [ih.1, ih.2, hleft, hright]

private theorem log_two_bounds :
    0.69314718055994530 ≤ log 2 ∧ log 2 ≤ 0.69314718055994532 := by
  have lo := sum_range_le_log_div (x := 1/3) (by norm_num) (by norm_num) 19
  have hi := log_div_le_sum_range_add (x := 1/3) (by norm_num) (by norm_num) 19
  norm_num [Finset.sum_range_succ] at lo hi
  constructor <;> linarith only [lo, hi]

set_option maxRecDepth 6000 in
theorem gamma_bounds :
    0.577215664901532 ≤ eulerMascheroniConstant ∧ eulerMascheroniConstant ≤ 0.577215664901541 := by
  have heval : roundedSum 1024 = 7509175672278133832883 := by decide +kernel
  have hh := harmonic_rounded 1024
  rw [heval] at hh
  have hl : log (1024 : ℝ) = 10 * log 2 := by
    rw [show (1024 : ℝ) = 2^10 by norm_num, log_pow]
    norm_num
  have hg := gamma_sandwich 1024 (by decide)
  norm_num only [lower, corrected, Nat.cast_ofNat] at hg hh
  rw [hl] at hg
  constructor <;> linarith only [hh.1, hh.2, hg.1, hg.2, log_two_bounds.1, log_two_bounds.2]

-- Scale C by 32 so the atanh arguments of both endpoints are below 0.116.
private theorem log_left : log 1.260947006748736 ≤ 0.23186303131680 := by
  have h := log_div_le_sum_range_add (x := 4077296980449/35327296980449)
    (by norm_num) (by norm_num) 9
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith only [h]

private theorem log_right : 0.23186303131684 ≤ log 1.2609470067488 := by
  have h := sum_range_le_log_div (x := 81545939609/706545939609)
    (by norm_num) (by norm_num) 9
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith only [h]

/-- Strict bounds on the normalizing constant in the dimension-two sieve. -/
theorem normalization_bounds :
    39404593960898 / (10 : ℝ)^15 < exp (-2 * eulerMascheroniConstant) / 8 ∧
    exp (-2 * eulerMascheroniConstant) / 8 < 39404593960900 / (10 : ℝ)^15 := by
  have hlog : log (4 * exp (-2 * eulerMascheroniConstant)) =
      2 * log 2 - 2 * eulerMascheroniConstant := by
    rw [log_mul (by norm_num) (exp_pos _).ne', log_exp, show (4 : ℝ) = 2^2 by norm_num,
      log_pow, Nat.cast_ofNat]
    ring
  have hl : 1.260947006748736 < 4 * exp (-2 * eulerMascheroniConstant) := by
    apply (log_lt_log_iff (by norm_num) (by positivity)).mp
    rw [hlog]
    linarith only [log_left, log_two_bounds.1, gamma_bounds.2]
  have hr : 4 * exp (-2 * eulerMascheroniConstant) < 1.2609470067488 := by
    apply (log_lt_log_iff (by positivity) (by norm_num)).mp
    rw [hlog]
    linarith only [log_right, log_two_bounds.2, gamma_bounds.1]
  constructor <;> linarith only [hl, hr]

end DimensionTwoSieve
