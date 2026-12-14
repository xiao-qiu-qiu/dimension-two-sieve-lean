import QBounds

namespace TwoSieve
open Finset Real

private theorem V_split {P D : Factors} (g : ℕ → ℝ) (hd : D ⊆ P) :
    V P g = V (P \ D) g * V D g := by
  unfold V
  rw [← prod_union sdiff_disjoint, sdiff_union_of_subset hd]

private theorem V_loss (D : Factors) (g : ℕ → ℝ) (hg : ∀ p ∈ D, 0 ≤ g p ∧ g p < 1) :
    1 - V D g ≤ ∑ p ∈ D, g p := by
  induction D using Finset.induction_on with
  | empty => simp [V]
  | @insert p d hp ih =>
    have hg' (r : ℕ) (hr : r ∈ d) := hg r (mem_insert_of_mem hr)
    have hle : V d g ≤ 1 := prod_le_one₀
      (fun r hr => sub_nonneg.mpr (hg' r hr).2.le)
      (fun r hr => sub_le_self _ (hg' r hr).1)
    rw [V, prod_insert hp, sum_insert hp]
    change 1 - (1-g p) * V d g ≤ _
    linarith only [ih hg', mul_le_mul_of_nonneg_left hle (hg p (mem_insert_self _ _)).1]

private noncomputable def event (P : Factors) (g : ℕ → ℝ) (S : Factors → Prop) [DecidablePred S] :=
  V P g * ∑ d ∈ P.powerset with S d, density (odds g) d

private theorem event_nonneg (P : Factors) (g : ℕ → ℝ) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (S : Factors → Prop) [DecidablePred S] : 0 ≤ event P g S :=
  mul_nonneg (prod_nonneg fun p hp => sub_nonneg.mpr (hg p hp).2.le) (sum_nonneg fun d hd =>
    density_odds_nonneg g d fun p hp => hg p (mem_powerset.mp (mem_filter.mp hd).1 hp))

private theorem event_compl (P : Factors) (g : ℕ → ℝ) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (S : Factors → Prop) [DecidablePred S] :
    event P g S + event P g (fun d => ¬ S d) = 1 := by
  unfold event
  rw [← mul_add, sum_filter_add_sum_filter_not, mul_sum]
  exact (bernoulli_moments P g (fun _ => 0) fun p hp => (hg p hp).2).1

private theorem event_restrict {P D : Factors} (g : ℕ → ℝ) (hd : D ⊆ P)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) (S : Factors → Prop) [DecidablePred S] :
    V D g * event (P \ D) g S ≤ event P g S := by
  unfold event
  rw [← mul_assoc, mul_comm (V D g), ← V_split g hd]
  refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ?_ ?_) ?_
  · intro d h
    obtain ⟨hi, hs⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hi).trans sdiff_subset), hs⟩
  · intro d hi _
    exact density_odds_nonneg g d fun p hp => hg p (mem_powerset.mp (mem_filter.mp hi).1 hp)
  · exact prod_nonneg fun p hp => sub_nonneg.mpr (hg p hp).2.le

/-- Removing coordinates changes any event probability by at most their total hit probability. -/
theorem concentration_remove {P D : Factors} (g : ℕ → ℝ) (hd : D ⊆ P)
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) (w v : ℝ) :
    |concentration (P \ D) g w v - concentration P g w v| ≤ ∑ p ∈ D, g p := by
  let S := fun d : Factors => (∏ p ∈ d, (p : ℝ)) < w ^ (v/2)
  let U := P \ D
  have hu (p : ℕ) (hp : p ∈ U) := hg p (mem_sdiff.mp hp).1
  have hsub := event_restrict g hd hg S
  have hc := event_restrict g hd hg (fun d => ¬ S d)
  have hsum := event_compl U g hu S
  have hv : 0 ≤ 1 - V D g := sub_nonneg.mpr (prod_le_one₀
    (fun p hp => sub_nonneg.mpr (hg p (hd hp)).2.le)
    (fun p hp => sub_le_self _ (hg p (hd hp)).1))
  change |event U g S - event P g S| ≤ _
  refine le_trans (b := 1 - V D g) (abs_le.mpr ⟨?_, ?_⟩) (V_loss D g fun p hp => hg p (hd hp))
  · linarith only [hc, event_compl P g hg S, hsum,
      mul_nonneg hv (event_nonneg U g hu S), congrArg (V D g * ·) hsum]
  · linarith only [hsub, hsum, mul_nonneg hv (event_nonneg U g hu (fun d => ¬ S d)),
      congrArg (V D g * ·) hsum]

variable {B w : ℝ} {g : ℕ → ℝ}

/-- Forcing a fixed set of hits shifts the cutoff and leaves the other trials independent. -/
theorem force_eq (hB : 2 ≤ B) (hg : Balanced B w g) (hw : 1 < w)
    (D : Factors) (hD : D ⊆ primes w) (u : ℝ) :
    V (primes w) g * (∑ d ∈ moduli (primes w) (w^(u/2)) with D ⊆ d, density (odds g) d) =
    density g D * concentration (primes w \ D) g w (u - ∑ p ∈ D, 2 * log p / log w) := by
  let P := primes w
  let R := P \ D
  let y := fun d : Factors => ∑ p ∈ d, 2 * log p / log w
  have hsplit (d : Factors) (hd : d ⊆ R) : Disjoint d D :=
    disjoint_left.mpr fun _ hp h => (mem_sdiff.mp (hd hp)).2 h
  have cutoff (d : Factors) (hd : d ⊆ R) :
      (∏ p ∈ d ∪ D, (p : ℝ)) < w^(u/2) ↔ (∏ p ∈ d, (p : ℝ)) < w^((u-y D)/2) := by
    have hs : d ∪ D ⊆ P := union_subset (hd.trans sdiff_subset) hD
    rw [log_cutoff _ (fun p hp => (Strict.prime_of_mem (hs hp)).one_le) _ _ hw,
      log_cutoff _ (fun p hp => (Strict.prime_of_mem (hs (mem_union_left D hp))).one_le) _ _ hw,
      sum_union (hsplit d hd), lt_sub_iff_add_lt]
  have heq :
      (∑ d ∈ moduli R (w^((u-y D)/2)), density (odds g) d * density (odds g) D) =
      ∑ d ∈ moduli P (w^(u/2)) with D ⊆ d, density (odds g) d := by
    refine sum_bij (fun d _ => d ∪ D) ?_ ?_ ?_ ?_
    · intro d hi
      obtain ⟨hs, ht⟩ := mem_filter.mp hi
      have hd := mem_powerset.mp hs
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (union_subset
        (hd.trans sdiff_subset) hD), (cutoff d hd).mpr ht⟩, subset_union_right⟩
    · intro d hd e he h
      have recover (a : Factors) (ha : a ∈ moduli R (w^((u-y D)/2))) : (a ∪ D) \ D = a := by
        have hdis := hsplit a (mem_powerset.mp (mem_filter.mp ha).1)
        ext p
        simp only [mem_sdiff, mem_union]
        exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨Or.inl h, disjoint_left.mp hdis h⟩⟩
      rw [← recover d hd, h, recover e he]
    · intro d hi
      obtain ⟨hs, hsub⟩ := mem_filter.mp hi
      obtain ⟨hp, ht⟩ := mem_filter.mp hs
      have hrest : d \ D ⊆ R := fun p h => mem_sdiff.mpr
        ⟨mem_powerset.mp hp (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
      have he := sdiff_union_of_subset hsub
      exact ⟨d \ D, mem_filter.mpr ⟨mem_powerset.mpr hrest,
        (cutoff _ hrest).mp (by rw [he]; exact ht)⟩, he⟩
    · intro d hi
      exact (prod_union (hsplit d (mem_powerset.mp (mem_filter.mp hi).1))).symm
  have hprod : V D g * density (odds g) D = density g D := by
    unfold V density
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    exact mul_div_cancel₀ _ (sub_pos.mpr (Strict.good hB hg p (hD hp)).2).ne'
  change V P g * _ = density g D * (V R g * ∑ d ∈ moduli R (w^((u-y D)/2)), density (odds g) d)
  rw [← heq, ← sum_mul, V_split g hD, ← hprod]
  unfold R P
  ring

theorem force_bound (hB : 2 ≤ B) (hg : Balanced B w g) (hw : 1 < w)
    (D : Factors) (hD : D ⊆ primes w) (u : ℝ) :
    |A * V (primes w) g * (∑ d ∈ moduli (primes w) (w^(u/2)) with D ⊆ d, density (odds g) d) -
      density g D * (A * concentration (primes w) g w (u - ∑ p ∈ D, 2 * log p / log w))| ≤
      density g D * (A * ∑ p ∈ D, g p) := by
  have hn : 0 ≤ density g D := prod_nonneg fun p hp => (Strict.good hB hg p (hD hp)).1
  rw [mul_assoc A, force_eq hB hg hw D hD u, mul_left_comm A, ← mul_sub, ← mul_sub,
    abs_mul, abs_of_nonneg hn, abs_mul, abs_of_pos A_pos]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (concentration_remove g hD (Strict.good hB hg) _ _) A_pos.le) hn

end TwoSieve
