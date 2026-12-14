import Admissible
import Model

namespace TwoSieve
open Finset Set MeasureTheory
noncomputable section

variable {σ u v r : ℝ}

theorem Admissible.model_bound (h : Admissible σ u r) : σ/A ≤ r := by
  obtain ⟨B,hB,g,hm⟩ := exists_model
  by_contra! hlt
  obtain ⟨K,_,z,hz⟩ := h B hB ((σ/A-r)/2) (half_pos (sub_pos.mpr hlt))
  obtain ⟨hg,hV,hw,_,hrem,hsurv⟩ := hm z
  let d : Sample := ⟨Factors,(primes z).powerset,modelWeight (primes z) g,id,g,1,hw,zero_le_one⟩
  have hs := hz z le_rfl d hg
  rw [show d.budget z (z^u) = 0 from hrem _] at hs
  simp only [d, Sample.sift, Sample.mainTerm, hsurv, mul_one,
    mul_zero, add_zero, ← mul_assoc] at hs
  have h₁ := (div_le_iff₀ A_pos).mpr (le_of_mul_le_mul_right hs hV)
  linarith

def edge (σ u : ℝ) := sInf {r | Admissible σ u r}
def upper (u : ℝ) := edge 1 u
def lower (u : ℝ) := -edge (-1) u

theorem Admissible.edge_le (h : Admissible σ u r) : edge σ u ≤ r :=
  csInf_le (s := {r | Admissible σ u r}) ⟨σ/A,fun _ ha => Admissible.model_bound ha⟩ h

theorem edge_admissible (hn : ∃ r, Admissible σ u r) : Admissible σ u (edge σ u) := by
  intro B hB ε he
  have hs : {r | Admissible σ u r}.Nonempty := hn
  obtain ⟨r,hr,hle⟩ := exists_lt_of_csInf_lt hs
    (show edge σ u < edge σ u + ε/2 from lt_add_of_pos_right _ (half_pos he))
  obtain ⟨K,hK,Z,hZ⟩ := (show Admissible σ u r from hr) B hB (ε/2) (half_pos he)
  refine ⟨K,hK,Z,fun z hz d hg => (hZ z hz d hg).trans ?_⟩
  exact add_le_add_left (mul_le_mul_of_nonneg_right (by linarith only [hle])
    (d.mainTerm_nonneg hB hg)) _

theorem upper_admissible (hu : 0 < u) : Admissible 1 u (upper u) := by
  obtain ⟨μ,hμ⟩ := law_exists
  exact edge_admissible ⟨_, hμ.first_upper hu⟩

theorem lower_admissible (u : ℝ) : Admissible (-1) u (-(lower u)) := by
  rw [lower, neg_neg]
  exact edge_admissible ⟨_,admissible_zero u⟩

theorem Admissible.le_lower (h : Admissible (-1) u (-r)) : r ≤ lower u :=
  le_neg.mpr h.edge_le

theorem lower_mono : Monotone lower :=
  fun u _ huv => ((lower_admissible u).raise huv).le_lower

theorem upper_anti : AntitoneOn upper (Ioi 0) :=
  fun _ hu _ _ huv => ((upper_admissible hu).raise huv).edge_le

theorem lower_nonneg (u : ℝ) : 0 ≤ lower u := by
  simpa [lower] using neg_nonneg.mpr (admissible_zero u).edge_le

theorem lower_le_constant (u : ℝ) : lower u ≤ 1/A := by
  have h := (lower_admissible u).model_bound
  rwa [neg_div,neg_le_neg_iff] at h

theorem constant_le_upper (hu : 0 < u) : 1/A ≤ upper u := (upper_admissible hu).model_bound

theorem Law.upper_le {μ : Measure ℝ} (h : Law μ) (hu : 0 < u) : upper u ≤ 1/q μ u :=
  (h.first_upper hu).edge_le

theorem lower_sieve_of_le (hr : r ≤ lower u) : LowerSieve u r :=
  ((lower_admissible u).weaken (neg_le_neg hr)).lowerSieve

end
end TwoSieve
