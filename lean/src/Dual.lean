import TrialCharge
import TrialLimit

namespace TwoSieve.Trial
open Finset Filter MeasureTheory
open scoped Topology
noncomputable section

variable (T : Trial) {μ : Measure ℝ} {u : ℝ} {L : ℕ → ℝ → ℝ}

def square (μ : Measure ℝ) (u : ℝ) := (1+2*T.Pq μ u)^2 / q μ u

def objective (μ : Measure ℝ) (u : ℝ) (L : ℕ → ℝ → ℝ) :=
  T.square μ u - 4*T.D - 2*T.J μ u - 4*T.K μ u + 2*T.cost L

private def finiteObjective (z u : ℝ) (g : ℕ → ℝ) (L : ℕ → ℝ → ℝ) (η : ℝ) :=
  (1 + dualMoment z u g (T.P z) (T.φ z) 1)^2 / (A * concentration (primes z) g z u) -
    dualMoment z u g (T.P z) (T.φ z) 2 - 2 * (∑ p ∈ T.P z, g p * T.φ z p) +
    (∑ p ∈ T.P z, g p * T.φ z p ^ 2 / T.price L (loc z p)) + η * ∑ p ∈ T.P z, g p

private theorem objective_limit (h : Law μ) (hu : 4 ≤ u) {B : ℝ} (hB : 2 ≤ B)
    (hL : ∀ j ∈ T.s, ContinuousOn (L j) (Set.Icc (T.a j) (T.b j)))
    (hp : ∀ j ∈ T.s, ∀ t ∈ Set.Icc (T.a j) (T.b j), 0 < L j t)
    (η : ℝ) :
    Tendsto (fun d : Input B => T.finiteObjective d.z u d.g L η) (Input.large B)
      (𝓝 (T.objective μ u L + η*T.G)) := by
  have hq := h.q_limit (tendsto_const_nhds (x := u)) (Input.tendsto_z (B := B))
    Input.g hB (Eventually.of_forall Input.hg)
  obtain ⟨h₁,h₂⟩ := T.moment_limit h hB u
  have hs := ((h₁.const_add 1).pow 2).div hq (h.q_pos (by linarith : 0 < u)).ne'
  have hlim := ((((hs.sub h₂).sub (T.phi_limit.const_mul 2)).add
    (T.cost_limit hL hp (T.price_eq L))).add (T.g_limit.const_mul η))
  have he : T.objective μ u L =
      (1+2*T.Pq μ u)^2 / q μ u - (2*T.J μ u + 4*T.K μ u) - 2*(2*T.D) + 2*T.cost L := by
    unfold objective square
    ring
  rw [he]
  exact hlim

theorem admissible (h : Law μ) (hu : 4 ≤ u) (hu' : u ≤ 9)
    (hL : ∀ j ∈ T.s, ContinuousOn (L j) (Set.Icc (T.a j) (T.b j)))
    (hp : ∀ j ∈ T.s, ∀ t ∈ Set.Icc (T.a j) (T.b j), 0 < L j t)
    (hl : ∀ j ∈ T.s, ∀ t ∈ Set.Icc (T.a j) (T.b j), L j t ≤ lower (u-t)) :
    Admissible 1 u (T.objective μ u L) := by
  intro B hB ε he
  let C := 1 + 26*9/T.δ
  obtain ⟨η,hη,hsmall⟩ := exists_pos_mul_lt he ((1+C)^2*T.G)
  obtain ⟨K,hK,Z,hZ⟩ := T.uniform_charge hB hL hl hη
  have ht := T.objective_limit h hu hB hL hp ((1+C)^2*η)
  have hlt : T.objective μ u L + (1+C)^2*η*T.G < T.objective μ u L + ε := by
    linarith only [hsmall]
  obtain ⟨W,hW⟩ := Input.uniform (B := B)
    (P := fun z g => T.finiteObjective z u g L ((1+C)^2*η) ≤ T.objective μ u L + ε)
    (ht.eventually (ge_mem_nhds hlt))
  have hδ := T.hδ
  refine ⟨C^2 + (1+C)^2*K*(9/T.δ),by positivity,max 2 (max Z W),fun z hz d hg => ?_⟩
  obtain ⟨hz2,hzZ,hzW⟩ := (max_le_iff.mp hz).imp_right max_le_iff.mp
  have hz1 : 1 < z := by linarith
  have hd := d.dual_bridge hz1 hu hu' hB hg T.hδ (T.subset hz1) (T.large hz1)
    (T.phi_bounds hz1) (T.price_pos hp hz1) hK hη.le (hZ z hzZ d hg)
  rw [one_mul,mul_comm (T.objective μ u L + ε)]
  exact hd.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (hW z hzW d.g hg) (d.mainTerm_nonneg hB hg)) _)

theorem upper_le_objective (h : Law μ) (hu : 4 ≤ u) (hu' : u ≤ 9)
    (hL : ∀ j ∈ T.s, ContinuousOn (L j) (Set.Icc (T.a j) (T.b j)))
    (hp : ∀ j ∈ T.s, ∀ t ∈ Set.Icc (T.a j) (T.b j), 0 < L j t)
    (hl : ∀ j ∈ T.s, ∀ t ∈ Set.Icc (T.a j) (T.b j), L j t ≤ lower (u-t)) :
    upper u ≤ T.objective μ u L :=
  (T.admissible h hu hu' hL hp hl).edge_le

end
end TwoSieve.Trial
