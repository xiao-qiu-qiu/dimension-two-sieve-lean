import DualMoment
import Admissible
import Force

namespace TwoSieve
open Finset Real Filter MeasureTheory Strict
open scoped Topology
noncomputable section

variable {μ : Measure ℝ} {B z u δ : ℝ} {g : ℕ → ℝ} {P : Factors}

theorem uniform_compact {ι : Type*} {l : Filter ι} {a b : ℝ} {P : ι → ℝ → Prop}
    (h : ∀ t ∈ Set.Icc a b, ∀ᶠ p in l ×ˢ 𝓝 t, P p.1 p.2) :
    ∀ᶠ i in l, ∀ t ∈ Set.Icc a b, P i t := by
  have he : ∀ᶠ p in l ×ˢ 𝓝ˢ (Set.Icc a b), P p.1 p.2 := by
    rw [isCompact_Icc.prod_nhdsSet_eq_biSup]
    simpa only [eventually_iSup] using h
  exact he.curry.mono fun _ h' => h'.self_of_nhdsSet

theorem Law.q_uniform (h : Law μ) (hB : 2 ≤ B) (a b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d in Input.large B, ∀ t ∈ Set.Icc a b,
      |A * concentration (primes d.z) d.g d.z t - q μ t| ≤ ε := by
  refine uniform_compact (P := fun d : Input B => fun t =>
    |A * concentration (primes d.z) d.g d.z t - q μ t| ≤ ε) fun t _ => ?_
  have hv : Tendsto Prod.snd (Input.large B ×ˢ 𝓝 t) (𝓝 t) := tendsto_snd
  have hw := (Input.tendsto_z (B := B)).comp
    (tendsto_fst (g := 𝓝 t))
  have hc := h.q_limit hv hw (fun p => p.1.g) hB (Eventually.of_forall fun p => p.1.hg)
  have hs := (hc.sub ((h.q_continuous.tendsto t).comp hv)).abs
  rw [sub_self, abs_zero] at hs
  exact hs.eventually (ge_mem_nhds he)

def forced (z u : ℝ) (g : ℕ → ℝ) (D : Factors) :=
  A * V (primes z) g *
    (∑ e ∈ moduli (primes z) (z^(u/2)) with D ⊆ e, density (odds g) e)

lemma dualMoment_one (z u : ℝ) (g : ℕ → ℝ) (P : Factors) (φ : ℕ → ℝ) :
    dualMoment z u g P φ 1 = ∑ p ∈ P, φ p * forced z u g {p} := by
  unfold dualMoment dualM forced
  simp only [pow_one, sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_left_comm (φ p), sum_filter, mul_sum]
  simp [ite_mul, mul_ite, mul_sum]

lemma dualMoment_two (z u : ℝ) (g : ℕ → ℝ) (P : Factors) (φ : ℕ → ℝ) :
    dualMoment z u g P φ 2 =
      (∑ p ∈ P, φ p ^ 2 * forced z u g {p}) +
      ∑ p ∈ P, ∑ r ∈ P, if p = r then 0 else φ p * φ r * forced z u g {p,r} := by
  have hex : dualMoment z u g P φ 2 =
      ∑ p ∈ P, ∑ r ∈ P, φ p * φ r * forced z u g {p,r} := by
    unfold dualMoment dualM forced
    simp only [sq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases hp : p ∈ e <;> by_cases hr : r ∈ e <;>
      simp [hp, hr, insert_subset_iff]
    ring
  rw [hex, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have aux : φ p ^ 2 * forced z u g {p} =
      ∑ r ∈ P, if p = r then φ p * φ r * forced z u g {p,r} else 0 := by
    simp [hp, sq]
  rw [aux, ← sum_add_distrib]
  exact sum_congr rfl fun r _ => by split <;> simp

def loc (z : ℝ) (p : ℕ) := log p / log z

lemma loc_range (hz : 1 < z) {p : ℕ} (hp : p ∈ primes z) :
    loc z p ∈ Set.Icc 0 1 := by
  have hp0 := Nat.cast_pos (α := ℝ) |>.mpr (prime_of_mem hp).pos
  exact ⟨div_nonneg (log_natCast_nonneg _) (log_pos hz).le,
    div_le_one_of_le₀ (log_le_log hp0
      (Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hp).1)).le) (log_pos hz).le⟩

lemma loc_eq (z : ℝ) (p : ℕ) : 2 * log p / log z = 2 * loc z p := by
  rw [loc, mul_div_assoc]

lemma prime_small (hB : 2 ≤ B) (hδ : 0 < δ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d in Input.large B, ∀ p ∈ primes d.z, d.z^δ ≤ (p : ℝ) → d.g p ≤ ε := by
  have ht := (tendsto_const_nhds (x := B)).div_atTop
    ((tendsto_rpow_atTop hδ).comp (Input.tendsto_z (B := B)))
  filter_upwards [ht.eventually (ge_mem_nhds he),
    Input.tendsto_z.eventually (eventually_gt_atTop 1)] with d hd hz p hp hl
  have h0 := rpow_pos_of_pos (zero_lt_one.trans hz) δ
  exact ((d.hg.1 p hp).2.trans (min_le_left _ _)).trans
    ((div_le_div_of_nonneg_left (by linarith) h0 hl).trans hd)

end
end TwoSieve
