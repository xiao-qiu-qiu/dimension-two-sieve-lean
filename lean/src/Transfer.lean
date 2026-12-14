import Envelope
import FirstFibre
import BuchstabIntegral

namespace TwoSieve
open Finset Real Filter Strict
open scoped Topology

def LocalEstimate (B σ u r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∃ Z : ℝ, ∀ z : ℝ, Z ≤ z →
    ∀ d : Sample, Balanced B z d.g →
    σ * d.sift z ≤ (r + ε) * d.mainTerm z + K * d.budget z (z ^ u)

variable {B σ a b r t : ℝ}

lemma LocalEstimate.weaken (h : LocalEstimate B σ a r) (hB : 2 ≤ B) (hrt : r ≤ t) :
    LocalEstimate B σ a t := by
  intro ε he
  obtain ⟨K,hK,Z,hZ⟩ := h ε he
  refine ⟨K,hK,Z,fun z hz d hg => (hZ z hz d hg).trans ?_⟩
  exact add_le_add_left (mul_le_mul_of_nonneg_right (add_le_add_left hrt ε)
    (d.mainTerm_nonneg hB hg)) _

private lemma transfer_limit (hB : 2 ≤ B) (ha : 0 < a) (hab : a ≤ b)
    (r t δ : ℝ) :
    Tendsto (fun d : Input B =>
      (r+δ) * (V (primes (d.z^(a/b))) d.g / V (primes d.z) d.g) +
      (t+δ) * (V (primes (d.z^(a/b))) d.g / V (primes d.z) d.g - 1)) (Input.large B)
      (𝓝 ((r+δ) * (b/a)^2 + (t+δ) * ((b/a)^2 - 1))) := by
  have hb := ha.trans_le hab
  have hv := prime_V_ratio_fixed hB Input.tendsto_z (Eventually.of_forall Input.hg)
    (div_pos ha hb) (div_le_one_of_le₀ hab hb.le) le_rfl
  simp only [rpow_one, one_div, inv_div] at hv
  exact (hv.const_mul _).add ((hv.sub_const _).const_mul _)

lemma fibre_level_le {z a : ℝ} {p : ℕ} (ha : 0 < a)
    (hp : p ∈ primes z) : (p : ℝ)^(a-1) ≤ z^a / p := by
  have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr (prime_of_mem hp).pos
  rw [rpow_sub_one hp0.ne']
  exact div_le_div_of_nonneg_right (rpow_le_rpow hp0.le
    (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hp).1)).le ha.le) hp0.le

theorem LocalEstimate.transfer (hB : 2 ≤ B) (ha : 0 < a) (hab : a ≤ b)
    (hstart : LocalEstimate B σ b r) (hhit : LocalEstimate B (-σ) (a-1) t) :
    LocalEstimate B σ a (r*(b/a)^2 + t*((b/a)^2-1)) := by
  intro ε he
  obtain ⟨δ,hδ,hsmall⟩ := exists_pos_mul_lt he (2*(b/a)^2-1)
  obtain ⟨K,hK,Z,hZ⟩ := hstart δ hδ
  obtain ⟨J,hJ,W,hW⟩ := hhit δ hδ
  have hb := ha.trans_le hab
  have ht := transfer_limit hB ha hab r t δ
  have hlt : (r+δ) * (b/a)^2 + (t+δ) * ((b/a)^2 - 1) <
      r*(b/a)^2 + t*((b/a)^2-1) + ε := by linarith only [hsmall]
  obtain ⟨T,hT⟩ := Input.uniform (B := B)
    (P := fun z g => (r+δ) * (V (primes (z^(a/b))) g / V (primes z) g) +
      (t+δ) * (V (primes (z^(a/b))) g / V (primes z) g - 1) ≤
      r*(b/a)^2 + t*((b/a)^2-1) + ε) (ht.eventually (ge_mem_nhds hlt))
  obtain ⟨L,hL⟩ := eventually_atTop.1
    ((tendsto_rpow_atTop (div_pos ha hb)).eventually (eventually_ge_atTop (max Z W)))
  refine ⟨K+J,add_nonneg hK hJ,max 2 (max T L),fun z hz d hg => ?_⟩
  obtain ⟨hz2,hzT,hzL⟩ := (max_le_iff.mp hz).imp_right max_le_iff.mp
  have hz1 : 1 < z := by linarith
  let y := z^(a/b)
  have hy : y ≤ z := rpow_le_self_of_one_le hz1.le (div_le_one_of_le₀ hab hb.le)
  have hyL : max Z W ≤ y := hL z hzL
  have hs := hZ y (le_of_max_le_left hyL) d (hg.restrict hy)
  have hyb : y^b = z^a := by
    rw [show y = z^(a/b) from rfl, ← rpow_mul (zero_lt_one.trans hz1).le,
      div_mul_cancel₀ _ hb.ne']
  rw [hyb] at hs
  have hf : ∑ p ∈ band z y, -σ * (d.fibre p).sift p ≤
      ∑ p ∈ band z y, ((t+δ)*(d.fibre p).mainTerm p + J*(d.fibre p).budget p (z^a/p)) := by
    refine sum_le_sum fun p hp => ?_
    have hpz := (mem_filter.mp hp).1
    have hpp := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hpz).1)
    refine (hW p ((le_of_max_le_right hyL).trans (band_lower hp)) (d.fibre p)
      (hg.restrict hpp.le)).trans ?_
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      ((d.fibre p).budget_mono le_rfl (fibre_level_le ha hpz)) hJ) _
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, d.fibre_main hB hg hy] at hf
  have hb₁ := mul_le_mul_of_nonneg_left (d.budget_mono hy (le_refl (z^a))) hK
  have hb₂ := mul_le_mul_of_nonneg_left ((d.fibre_budget hB hg hy (z^a)).trans
    (show d.budget z (z^a) / 3 ≤ d.budget z (z^a) by
      linarith only [d.budget_nonneg z (z^a)])) hJ
  have hm := mul_le_mul_of_nonneg_right (hT z hzT d.g hg) (d.mainTerm_nonneg hB hg)
  have hv : V (primes y) d.g / V (primes z) d.g * d.mainTerm z = d.mainTerm y := by
    unfold Sample.mainTerm
    field_simp [(hg.v_pos hB).ne']
  rw [add_mul, mul_assoc, mul_assoc (t+δ), sub_mul, one_mul, hv] at hm
  rw [d.fibre_sift hy]
  linarith only [hs,hf,hb₁,hb₂,hm]

theorem Admissible.transfer (ha : 0 < a) (hab : a ≤ b)
    (hstart : Admissible σ b r) (hhit : Admissible (-σ) (a-1) t) :
    Admissible σ a (r*(b/a)^2 + t*((b/a)^2-1)) :=
  fun B hB => LocalEstimate.transfer hB ha hab (hstart B hB) (hhit B hB)

theorem buchstab_lower_step (ha : 1 < a) (hab : a ≤ b) :
    b^2 * lower b - (b^2-a^2) * upper (a-1) ≤ a^2 * lower a := by
  have ha0 := zero_lt_one.trans ha
  have h := Admissible.transfer ha0 hab (lower_admissible b)
    (by simpa using upper_admissible (sub_pos.mpr ha) :
      Admissible (- -1) (a-1) (upper (a-1)))
  have he := h.edge_le
  rw [show edge (-1) a = -lower a by simp [lower]] at he
  field_simp at he
  linarith only [he]

theorem buchstab_upper_step (ha : 0 < a) (hab : a ≤ b) :
    a^2 * upper a ≤ b^2 * upper b - (b^2-a^2) * lower (a-1) := by
  have he := (Admissible.transfer ha hab (upper_admissible (ha.trans_le hab))
    (lower_admissible (a-1))).edge_le
  change upper a ≤ _ at he
  field_simp at he
  linarith only [he]

theorem buchstab_lower (ha : 1 < a) (hab : a ≤ b) :
    b^2 * lower b - (∫ x in a..b, 2*x*upper (x-1)) ≤ a^2 * lower a :=
  buchstab_integral_lower (zero_lt_one.trans ha) hab
    (upper_anti.mono (fun _ hx => (sub_pos.mpr ha).trans_le hx.1))
    (fun _ _ hs hst _ => buchstab_lower_step (ha.trans_le hs) hst)

theorem buchstab_upper (ha : 0 < a) (hab : a ≤ b) :
    a^2 * upper a ≤ b^2 * upper b - (∫ x in a..b, 2*x*lower (x-1)) :=
  buchstab_integral_upper ha hab (lower_mono.monotoneOn _)
    (fun _ _ hs hst _ => buchstab_upper_step (ha.trans_le hs) hst)

end TwoSieve
