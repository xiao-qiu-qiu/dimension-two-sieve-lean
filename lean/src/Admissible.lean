import QBounds
import PrimeMeasure

namespace TwoSieve
open Finset Filter Real MeasureTheory Strict
open scoped Topology
noncomputable section

structure Sample where
  Ω : Type
  s : Finset Ω
  w : Ω → ℝ
  hits : Ω → Factors
  g : ℕ → ℝ
  X : ℝ
  hw : ∀ a ∈ s, 0 ≤ w a
  hX : 0 ≤ X

namespace Sample
variable (d : Sample)

def sift (z : ℝ) := survivors d.s d.w d.hits (primes z)
def mainTerm (z : ℝ) := A * d.X * V (primes z) d.g
def err (e : Factors) := intersectionMass d.s d.w d.hits e - d.X * density d.g e
def budget (z Y : ℝ) := remainder (moduli (primes z) Y) d.err

lemma sift_nonneg (z : ℝ) : 0 ≤ d.sift z := by
  classical
  exact sum_nonneg fun x hx => by split <;> simp [d.hw x hx]

lemma budget_nonneg (z Y : ℝ) : 0 ≤ d.budget z Y := by
  unfold budget remainder
  exact sum_nonneg fun _ _ => by positivity

lemma budget_mono {z w Y T : ℝ} (hz : z ≤ w) (hY : Y ≤ T) :
    d.budget z Y ≤ d.budget w T := by
  unfold budget remainder
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro e he
  obtain ⟨hs, hl⟩ := mem_moduli.mp he
  exact mem_moduli.mpr ⟨hs.trans (prime_subset hz), hl.trans_le hY⟩

lemma mainTerm_nonneg {B z : ℝ} (hB : 2 ≤ B) (hg : Balanced B z d.g) :
    0 ≤ d.mainTerm z :=
  mul_nonneg (mul_nonneg A_pos.le d.hX)
    (prod_nonneg fun p hp => sub_nonneg.mpr (good hB hg p hp).2.le)

end Sample

lemma Balanced.restrict {B z y : ℝ} {g : ℕ → ℝ} (hg : Balanced B z g) (hy : y ≤ z) :
    Balanced B y g :=
  ⟨fun p hp => hg.1 p (prime_subset hy hp), fun u hu huy => hg.2 u hu (huy.trans hy)⟩

lemma Balanced.v_pos {B z : ℝ} {g : ℕ → ℝ} (hg : Balanced B z g) (hB : 2 ≤ B) :
    0 < V (primes z) g := prod_pos fun p hp => sub_pos.mpr (good hB hg p hp).2

/-- `σ = 1` gives an upper bound. `σ = -1` bounds the negative of the sifted mass. -/
def Admissible (σ u r : ℝ) : Prop :=
  ∀ B : ℝ, 2 ≤ B → ∀ ε : ℝ, 0 < ε →
  ∃ K : ℝ, 0 ≤ K ∧ ∃ Z : ℝ, ∀ z : ℝ, Z ≤ z → ∀ d : Sample, Balanced B z d.g →
    σ * d.sift z ≤ (r + ε) * d.mainTerm z + K * d.budget z (z ^ u)

variable {σ u v r t : ℝ}

lemma Admissible.weaken (h : Admissible σ u r) (hrt : r ≤ t) : Admissible σ u t := by
  intro B hB ε he
  obtain ⟨K,hK,Z,hZ⟩ := h B hB ε he
  refine ⟨K,hK,Z,fun z hz d hg => (hZ z hz d hg).trans ?_⟩
  exact add_le_add_left (mul_le_mul_of_nonneg_right (add_le_add_left hrt ε)
    (d.mainTerm_nonneg hB hg)) _

lemma Admissible.raise (h : Admissible σ u r) (huv : u ≤ v) : Admissible σ v r := by
  intro B hB ε he
  obtain ⟨K,hK,Z,hZ⟩ := h B hB ε he
  refine ⟨K,hK,max 1 Z,fun z hz d hg => (hZ z (le_of_max_le_right hz) d hg).trans ?_⟩
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (d.budget_mono le_rfl (rpow_le_rpow_of_exponent_le (le_of_max_le_left hz) huv)) hK) _

lemma admissible_zero (u : ℝ) : Admissible (-1) u 0 := by
  intro B hB ε he
  refine ⟨0,le_rfl,0,fun z _ d hg => ?_⟩
  simp only [zero_mul, add_zero, zero_add, neg_one_mul]
  exact (neg_nonpos.mpr (d.sift_nonneg z)).trans (mul_nonneg he.le (d.mainTerm_nonneg hB hg))

theorem Admissible.lowerSieve (h : Admissible (-1) u (-r)) : LowerSieve u r := by
  intro B hB ε he
  obtain ⟨K,hK,Z,hZ⟩ := h B hB (ε/2) (half_pos he)
  refine ⟨Z, (ε/2*A)/(K+1), div_pos (mul_pos (half_pos he) A_pos) (by positivity), ?_⟩
  intro z hz g hg Ω s w hits X hw hX hr
  let d : Sample := ⟨Ω,s,w,hits,g,X,hw,hX.le⟩
  change d.budget z (z^u) ≤ _ at hr
  have hmul := mul_le_mul_of_nonneg_left hr (show 0 ≤ K+1 by positivity)
  rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : K+1 ≠ 0)] at hmul
  have hs := hZ z hz d hg
  change (r-ε)*A*d.X*V (primes z) d.g ≤ d.sift z
  change (K+1)*d.budget z (z^u) ≤ ε/2*A*(d.X*V (primes z) d.g) at hmul
  unfold Sample.mainTerm at hs
  linarith only [hs,hmul,d.budget_nonneg z (z^u)]

/-- Limits along the filter below are uniform over all allowed local densities. -/
structure Input (B : ℝ) where
  z : ℝ
  g : ℕ → ℝ
  hg : Balanced B z g

namespace Input
variable {B : ℝ}

def large (B : ℝ) : Filter (Input B) := comap Input.z atTop

lemma tendsto_z : Tendsto Input.z (large B) atTop := tendsto_comap

lemma uniform {P : ℝ → (ℕ → ℝ) → Prop}
    (h : ∀ᶠ d in large B, P d.z d.g) :
    ∃ Z : ℝ, ∀ z ≥ Z, ∀ g, Balanced B z g → P z g := by
  obtain ⟨Z,hZ⟩ := eventually_atTop.1 (eventually_comap.1 h)
  exact ⟨Z,fun z hz g hg => hZ z hz ⟨z,g,hg⟩ rfl⟩

end Input

theorem Law.q_pos {μ : Measure ℝ} (h : Law μ) {u : ℝ} (hu : 0 < u) : 0 < q μ u := by
  have hm := lt_min hu (show (0:ℝ) < 2 by norm_num)
  have he := h.q_initial hm.le (min_le_right _ _)
  exact lt_of_lt_of_le (he.symm ▸ sq_pos_of_pos hm : 0 < q μ (min u 2)) (h.q_mono (min_le_left _ _))

theorem Law.first_upper {μ : Measure ℝ} (h : Law μ) {u : ℝ} (hu : 0 < u) :
    Admissible 1 u (1 / q μ u) := by
  intro B hB ε he
  have ht := h.q_limit (tendsto_const_nhds (x := u)) (Input.tendsto_z (B := B))
    Input.g hB (Eventually.of_forall Input.hg)
  have hlim := (tendsto_const_nhds (x := (1:ℝ))).div ht (h.q_pos hu).ne'
  obtain ⟨Z,hZ⟩ := Input.uniform (B := B)
    (P := fun z g => 1 / (A * concentration (primes z) g z u) ≤ 1/q μ u + ε)
    (hlim.eventually (ge_mem_nhds (lt_add_of_pos_right _ he)))
  refine ⟨1,zero_le_one,max 2 Z,fun z hz d hg => ?_⟩
  have hz1 : 1 < z := lt_of_lt_of_le (by norm_num) (le_of_max_le_left hz)
  have hR := one_lt_rpow hz1 (half_pos hu)
  have hs := upper_at_level d.s d.w d.hits d.hw (primes z)
    (fun _ hp => (prime_of_mem hp).one_le) d.g (good hB hg) d.X _ hR
  rw [← rpow_mul_natCast (zero_lt_one.trans hz1).le] at hs
  norm_num at hs
  rw [one_mul,one_mul]
  refine hs.trans (add_le_add_left ?_ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hZ z (le_of_max_le_right hz) d.g hg)
    (d.mainTerm_nonneg hB hg))
  have ha := A_pos
  have hv := hg.v_pos hB
  unfold concentration Sample.mainTerm
  apply le_of_eq
  rw [← mul_assoc, one_div, mul_inv, mul_inv]
  field_simp

end
end TwoSieve
