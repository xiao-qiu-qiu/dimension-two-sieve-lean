import QBounds

namespace TwoSieve
open Real Finset

variable {z u δ B : ℝ} {P : Factors} {g : ℕ → ℝ}

theorem marked_card (hz : 1 < z) (hδ : 0 < δ) (hlarge : ∀ p ∈ P, z^δ ≤ p)
    (d : Factors) (hd : d ∈ moduli (primes z) (z^u)) : ((d ∩ P).card : ℝ) ≤ u/δ := by
  obtain ⟨hs, hl⟩ := mem_moduli.mp hd
  have hp (p : ℕ) (h : p ∈ d) : 0 < (p : ℝ) :=
    by exact_mod_cast (Strict.prime_of_mem (hs h)).pos
  have hz0 := zero_lt_one.trans hz
  have ht := log_lt_log (prod_pos hp) hl
  rw [log_prod (fun p h => (hp p h).ne'), log_rpow hz0] at ht
  rw [le_div_iff₀ hδ, ← mul_le_mul_iff_left₀ (log_pos hz), mul_assoc]
  calc
    _ = ∑ _p ∈ d ∩ P, δ * log z := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ d ∩ P, log (p : ℝ) := by
      refine sum_le_sum fun p h => ?_
      rw [← log_rpow hz0]
      exact log_le_log (rpow_pos_of_pos hz0 _) (hlarge p (mem_inter.mp h).2)
    _ ≤ ∑ p ∈ d, log (p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg inter_subset_left (fun p _ _ => log_natCast_nonneg p)
    _ ≤ _ := ht.le

private theorem marked_one (p : ℕ) (hp : p ∈ primes z) (u : ℝ) (r : Factors → ℝ) :
    remainder (moduli ((primes z).erase p) (z^u / p)) (fun d => r (insert p d)) ≤
      ∑ d ∈ moduli (primes z) (z^u) with p ∈ d, (3 : ℝ)^d.card * |r d| := by
  let F := moduli ((primes z).erase p) (z^u / p)
  have hn (d : Factors) (hd : d ∈ F) : p ∉ d := fun h =>
    (mem_erase.mp ((mem_moduli.mp hd).1 h)).1 rfl
  have hinj : Set.InjOn (insert p) (F : Set Factors) := by
    intro d hd e he eq
    have h := congrArg (fun a : Factors => a.erase p) eq
    simpa [hn d hd, hn e he] using h
  have hsub : F.image (insert p) ⊆ (moduli (primes z) (z^u)).filter (fun d => p ∈ d) := by
    intro d hd
    obtain ⟨e, he, rfl⟩ := mem_image.mp hd
    obtain ⟨hs, ht⟩ := mem_moduli.mp he
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Strict.prime_of_mem hp).pos
    refine mem_filter.mpr ⟨mem_moduli.mpr ⟨insert_subset hp (hs.trans (erase_subset _ _)), ?_⟩,
      mem_insert_self _ _⟩
    rw [prod_insert (hn e he), mul_comm]
    exact (lt_div_iff₀ hp0).mp ht
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  rw [sum_image hinj]
  refine sum_le_sum fun d hd => ?_
  rw [card_insert_of_notMem (hn d hd), pow_succ]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (by norm_num))
    (abs_nonneg _)

theorem marked_remainder (hz : 1 < z) (hδ : 0 < δ) (hP : P ⊆ primes z)
    (hlarge : ∀ p ∈ P, z^δ ≤ p) (u : ℝ) (r : Factors → ℝ) :
    (∑ p ∈ P, remainder (moduli ((primes z).erase p) (z^u / p)) (fun d => r (insert p d))) ≤
      (u/δ) * remainder (moduli (primes z) (z^u)) r := by
  refine (sum_le_sum fun p hp => marked_one p (hP hp) u r).trans ?_
  simp_rw [sum_filter]
  rw [sum_comm, remainder, mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul,
    show P.filter (fun p => p ∈ d) = d ∩ P by ext; simp [and_comm]]
  exact mul_le_mul_of_nonneg_right (marked_card hz hδ hlarge d hd) (by positivity)

theorem Balanced.erase (hg : Balanced B z g) (hB : 2 ≤ B) (p : ℕ) :
    Balanced (2*B) z (fun q => if q = p then 0 else g q) := by
  have hb : 0 < B := by linarith
  have hb' : B ≤ 2*B := by linarith
  constructor
  · intro q hq
    obtain ⟨hn, hu⟩ := hg.1 q hq
    have hle : g q ≤ min (2*B/q) (1 - 1/(2*B)) := by
      refine hu.trans (min_le_min (div_le_div_of_nonneg_right hb' (Nat.cast_nonneg _)) ?_)
      exact sub_le_sub_left (one_div_le_one_div_of_le hb hb') _
    dsimp only
    split
    · exact ⟨le_rfl, hn.trans hle⟩
    · exact ⟨hn, hle⟩
  · intro w hw hwz
    have hsum := abs_le.mp (hg.2 w hw hwz)
    have heq (q : ℕ) : (if q = p then 0 else g q) * log q =
        g q * log q - (if q = p then g p * log p else 0) := by
      by_cases h : q = p <;> simp [h]
    simp_rw [heq]
    rw [sum_sub_distrib, sum_ite_eq', abs_le]
    split
    · rename_i hp
      have hpz := Strict.prime_subset hwz hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (Strict.prime_of_mem hpz).pos
      have hlo := mul_nonneg (hg.1 p hpz).1 (log_natCast_nonneg p)
      have hhi : g p * log p ≤ B := by
        refine (mul_le_mul_of_nonneg_left (log_le_self hp0.le) (hg.1 p hpz).1).trans ?_
        exact (le_div_iff₀ hp0).mp ((hg.1 p hpz).2.trans (min_le_left _ _))
      constructor <;> linarith
    · constructor <;> linarith

end TwoSieve
