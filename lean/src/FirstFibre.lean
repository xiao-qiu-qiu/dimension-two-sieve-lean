import Admissible

/-! Exact first-hit splitting of a sample and its remainder budget. -/

namespace TwoSieve.Sample
open Finset Strict
noncomputable section

variable (d : Sample) {B z y : ℝ}

def fibre (p : ℕ) : Sample where
  Ω := d.Ω
  s := d.s.filter fun x => p ∈ d.hits x
  w := d.w
  hits := d.hits
  g := d.g
  X := d.X * max (d.g p) 0
  hw := fun x hx => d.hw x (mem_filter.mp hx).1
  hX := mul_nonneg d.hX (le_max_right _ _)

private lemma primes_at {p : ℕ} (hp : p ∈ primes z) : earlier (primes z) p = primes p := by
  have hpz : (p : ℝ) < z := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hp).1)
  simpa using lower_part hpz.le

private lemma telescope (P : Factors) (g : ℕ → ℝ) :
    (∑ p ∈ P, g p * V (earlier P p) g) = 1 - V P g := by
  induction P using Finset.induction_on_max with
  | empty => simp [V]
  | insert p P hp ih =>
    have hn : p ∉ P := fun h => (hp p h).false
    have ep : earlier (insert p P) p = P := by
      ext q
      simp only [earlier, mem_filter, mem_insert]
      exact ⟨fun h => h.1.resolve_left h.2.ne, fun h => ⟨Or.inr h, hp q h⟩⟩
    have eq (q : ℕ) (hq : q ∈ P) : earlier (insert p P) q = earlier P q := by
      ext r
      simp only [earlier, mem_filter, mem_insert]
      exact ⟨fun h => ⟨h.1.resolve_left (h.2.trans (hp q hq)).ne, h.2⟩,
        fun h => ⟨Or.inr h.1, h.2⟩⟩
    rw [sum_insert hn, ep, sum_congr rfl (fun q hq => by rw [eq q hq]), ih,
      show V (insert p P) g = (1 - g p) * V P g from prod_insert hn]
    ring

theorem fibre_main (hB : 2 ≤ B) (hg : Balanced B z d.g) (hy : y ≤ z) :
    ∑ p ∈ band z y, (d.fibre p).mainTerm p = d.mainTerm y - d.mainTerm z := by
  have he := sum_filter_add_sum_filter_not (primes z) (· < ⌈y⌉₊)
    (fun p => d.g p * V (primes p) d.g)
  simp only [not_lt] at he
  have ht (u : ℝ) : (∑ p ∈ primes u, d.g p * V (primes p) d.g) = 1 - V (primes u) d.g := by
    rw [← telescope]
    exact sum_congr rfl fun p hp => by rw [primes_at hp]
  change (∑ p ∈ earlier (primes z) ⌈y⌉₊, d.g p * V (primes p) d.g) +
    (∑ p ∈ band z y, d.g p * V (primes p) d.g) = _ at he
  rw [lower_part hy, ht, ht] at he
  calc
    _ = A * d.X * ∑ p ∈ band z y, d.g p * V (primes p) d.g := by
      rw [mul_sum]
      refine sum_congr rfl fun p hp => ?_
      simp only [mainTerm, fibre, max_eq_left (good hB hg p (mem_filter.mp hp).1).1]
      ring
    _ = _ := by
      unfold mainTerm
      rw [show (∑ p ∈ band z y, d.g p * V (primes p) d.g) =
        V (primes y) d.g - V (primes z) d.g by linarith only [he], mul_sub]

theorem fibre_sift (hy : y ≤ z) :
    d.sift z = d.sift y - ∑ p ∈ band z y, (d.fibre p).sift p := by
  unfold sift
  rw [first_hit_transfer d.s d.w d.hits (primes z) ⌈y⌉₊, lower_part hy]
  congr 1
  exact sum_congr rfl fun p hp => by rw [primes_at (mem_filter.mp hp).1]; rfl

private lemma fibre_err (p : ℕ) (hp : 0 ≤ d.g p) (e : Factors) (hn : p ∉ e) :
    (d.fibre p).err e = d.err (insert p e) := by
  have he : intersectionMass (d.s.filter (fun x => p ∈ d.hits x)) d.w d.hits e =
      intersectionMass d.s d.w d.hits (insert p e) := by
    unfold intersectionMass
    rw [sum_filter]
    exact sum_congr rfl fun x _ => by simp [insert_subset_iff, ite_and]
  simp only [err, fibre, max_eq_left hp, he, density, prod_insert hn, mul_assoc]

/-- The moduli charged by a fibre have largest prime `p ≥ y`, hence lie outside
the entire budget reserved for the smaller cutoff. -/
theorem fibre_budget_add (hB : 2 ≤ B) (hg : Balanced B z d.g) (hy : y ≤ z) (Y : ℝ) :
    d.budget y Y + 3 * ∑ p ∈ band z y, (d.fibre p).budget p (Y/p) ≤ d.budget z Y := by
  let T := fun p : ℕ => moduli (primes p) (Y/p)
  have hlt (p : ℕ) (_ : p ∈ band z y) (e : Factors) (he : e ∈ T p) (q : ℕ) (hq : q ∈ e) :
      q < p := by
    have h := mem_range.mp (mem_filter.mp ((mem_moduli.mp he).1 hq)).1
    simpa using h
  have hin (p : ℕ) (hp : p ∈ band z y) (e : Factors) (he : e ∈ T p) :
      insert p e ∈ moduli (primes z) Y \ moduli (primes y) Y := by
    have hpz := (mem_filter.mp hp).1
    have hp' := Nat.lt_ceil.mp (mem_range.mp (mem_filter.mp hpz).1)
    obtain ⟨hs, hv⟩ := mem_moduli.mp he
    refine mem_sdiff.mpr ⟨mem_moduli.mpr ⟨insert_subset_iff.mpr
      ⟨hpz, hs.trans (prime_subset hp'.le)⟩, ?_⟩, ?_⟩
    · rw [prod_insert (fun h => (hlt p hp e he p h).false), mul_comm]
      exact (lt_div_iff₀ (Nat.cast_pos.mpr (prime_of_mem hpz).pos)).mp hv
    · intro h
      have hpy := (mem_moduli.mp h).1 (mem_insert_self p e)
      exact (mem_filter.mp hp).2.not_gt (mem_range.mp (mem_filter.mp hpy).1)
  have hsum : (∑ p ∈ band z y, (d.fibre p).budget p (Y/p)) =
      ∑ p ∈ band z y, remainder (T p) (fun e => d.err (insert p e)) := by
    refine sum_congr rfl fun p hp => ?_
    unfold budget remainder
    refine sum_congr rfl fun e he => ?_
    dsimp only
    rw [d.fibre_err p (good hB hg p (mem_filter.mp hp).1).1 e (fun h => (hlt p hp e he p h).false)]
  rw [hsum]
  refine (add_le_add_right (TwoSieve.fibre_budget (band z y) T _ d.err hlt hin) _).trans ?_
  have hsub : moduli (primes y) Y ⊆ moduli (primes z) Y := by
    intro e he
    obtain ⟨hs, hl⟩ := mem_moduli.mp he
    exact mem_moduli.mpr ⟨hs.trans (prime_subset hy), hl⟩
  unfold budget remainder
  rw [add_comm, sum_sdiff hsub]

theorem fibre_budget (hB : 2 ≤ B) (hg : Balanced B z d.g) (hy : y ≤ z) (Y : ℝ) :
    (∑ p ∈ band z y, (d.fibre p).budget p (Y/p)) ≤ d.budget z Y / 3 := by
  linarith only [d.fibre_budget_add hB hg hy Y, d.budget_nonneg y Y]

end
end TwoSieve.Sample
