import TrialPair
import GridStep

/-! Integer evaluation of the block-pair contribution using the half-mesh q table. -/

namespace TwoSieve.Grid
open Finset MeasureTheory

def center (mass moment : ℕ) : ℕ := up (1000000*moment) mass

def pairInterp (ql : ℕ → ℕ) (v : ℕ) : ℕ :=
  let j := v / 1000000
  let r := v % 1000000
  ((1000000-r)*ql j + r*ql (j+1)) / 1000000

def pairStep (ql : ℕ → ℕ) (i massA momentA massB momentB : ℕ) : ℕ :=
  let v := (2*i+1)*1000000 - 2*center massA momentA - 2*center massB momentB
  massA*massB*pairInterp ql v

private def blockSum (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec 0 (fun j s => s + f j) n

private lemma blockSum_eq (n : ℕ) (f : ℕ → ℕ) :
    blockSum n f = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [blockSum]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    rfl

def pairGross (ql : ℕ → ℕ) (i : ℕ) (mass moment : ℕ → ℕ) : ℕ :=
  blockSum 100 fun j => blockSum 100 fun k =>
    pairStep ql i (mass j) (moment j) (mass k) (moment k)

def pairDebit (mass : ℕ → ℕ) : ℕ := (blockSum 100 mass)^2 * 401000000

lemma pairGross_eq (ql : ℕ → ℕ) (i : ℕ) (mass moment : ℕ → ℕ) :
    pairGross ql i mass moment =
      ∑ j ∈ range 100, ∑ k ∈ range 100, pairStep ql i (mass j) (moment j) (mass k) (moment k) := by
  simp only [pairGross, blockSum_eq]

lemma pairDebit_eq (mass : ℕ → ℕ) :
    pairDebit mass = (∑ j ∈ range 100, mass j)^2 * 401000000 := by
  rw [pairDebit, blockSum_eq]

def pairTotal (ql : ℕ → ℕ) (i : ℕ) (mass moment : ℕ → ℕ) : ℕ :=
  pairGross ql i mass moment - pairDebit mass

def pairValid (ql : ℕ → ℕ) (i : ℕ) (mass moment : ℕ → ℕ) : Bool :=
  decide (pairDebit mass ≤ pairGross ql i mass moment)

variable {μ : Measure ℝ} {ql : ℕ → ℕ} {i : ℕ}

private lemma center_bounds {m n : ℕ} (hm : 0 < m) (hn : n ≤ 2000*m) :
    center m n ≤ 2000000000 ∧ (n : ℝ)/(2000*m) ≤ (center m n : ℝ)/2000000000 := by
  constructor
  · unfold center up
    rw [Nat.le_iff_lt_add_one, Nat.div_lt_iff_lt_mul hm]
    omega
  · have hp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hc : 1000000*(n:ℝ) ≤ (center m n : ℝ)*m := by
      exact_mod_cast up_spec (1000000*n) m hm
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hc]

private lemma pairInterp_bound (H : Law μ)
    (hq : ∀ j ≤ 18000, (ql j : ℝ) ≤ q μ (j/2000) * 10^12)
    {v : ℕ} (hv : v < 18000000000) :
    (pairInterp ql v : ℝ) ≤ 10^12 * q μ ((v:ℝ)/2000000000) + 125000 := by
  let j := v / 1000000
  let r := v % 1000000
  have hr : r < 1000000 := Nat.mod_lt _ (by decide)
  have hj : j+1 ≤ 18000 := by unfold j; omega
  have hv' : (v : ℝ) = 1000000*(j:ℝ) + (r:ℝ) := by
    exact_mod_cast (Nat.div_add_mod v 1000000).symm
  have hr' : (r:ℝ) ≤ 1000000 := by exact_mod_cast hr.le
  have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  let a := (j:ℝ)/2000
  let b := ((j+1 : ℕ):ℝ)/2000
  let x := (v:ℝ)/2000000000
  have hba : b-a = 1/2000 := by unfold b a; push_cast; ring
  have hxa : x-a = (r:ℝ)/2000000000 := by unfold x a; linarith only [hv']
  have hbx : b-x = (1000000-(r:ℝ))/2000000000 := by linarith only [hba,hxa]
  have hchord := (abs_le.mp (H.q_interpolation (a := a) (b := b) (x := x)
    (by unfold a; positivity) (by linarith only [hba])
    ⟨by linarith only [hxa,h0], by linarith only [hbx,hr']⟩)).1
  rw [hba, hxa, hbx] at hchord
  have hfloor : (pairInterp ql v : ℝ)*1000000 ≤
      (((1000000-r)*ql j + r*ql (j+1) : ℕ):ℝ) := by
    exact_mod_cast Nat.div_mul_le_self ((1000000-r)*ql j + r*ql (j+1)) 1000000
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hr.le, Nat.cast_ofNat] at hfloor
  have hL : (ql j:ℝ) ≤ q μ a * 10^12 := hq j (by omega)
  have hR : (ql (j+1):ℝ) ≤ q μ b * 10^12 := hq (j+1) hj
  change (pairInterp ql v : ℝ) ≤ 10^12 * q μ x + 125000
  linarith only [hfloor, hchord, mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hr'),
    mul_le_mul_of_nonneg_left hR h0]

/-- The arguments `A,B` are integer masses and `M,N` the corresponding moments.
Empty blocks contribute zero even if the stored moment is arbitrary. -/
theorem pairStep_spec (H : Law μ)
    (hq : ∀ j ≤ 18000, (ql j : ℝ) ≤ q μ (j/2000) * 10^12)
    (hi : 4000 ≤ i) (hi' : i < 9000) {A M B N : ℕ}
    (hA : 0 < A → M ≤ 2000*A) (hB : 0 < B → N ≤ 2000*B) :
    ((pairStep ql i A M B N : ℝ) - (A:ℝ)*B*401000000) / 10^38 ≤
      ((A:ℝ) / 10^13) * ((B:ℝ) / 10^13) *
      (q μ ((2*(i:ℝ)+1)/2000 - 2*((M:ℝ)/(2000*A)) - 2*((N:ℝ)/(2000*B))) -
        1/(6*10^6) - 4/10^4) := by
  rcases Nat.eq_zero_or_pos A with rfl | hA'
  · simp [pairStep]
  rcases Nat.eq_zero_or_pos B with rfl | hB'
  · simp [pairStep]
  obtain ⟨hu, hx⟩ := center_bounds hA' (hA hA')
  obtain ⟨hv, hy⟩ := center_bounds hB' (hB hB')
  let v := (2*i+1)*1000000 - 2*center A M - 2*center B N
  have hv' : v < 18000000000 := by unfold v; omega
  have harg : (v:ℝ)/2000000000 ≤
      (2*(i:ℝ)+1)/2000 - 2*((M:ℝ)/(2000*A)) - 2*((N:ℝ)/(2000*B)) := by
    unfold v
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    linarith only [hx, hy]
  have hq' := H.q_mono harg
  have h := pairInterp_bound H hq hv'
  have hbase : (pairInterp ql v : ℝ) - 401000000 ≤ 10^12 *
      (q μ ((2*(i:ℝ)+1)/2000 - 2*((M:ℝ)/(2000*A)) - 2*((N:ℝ)/(2000*B))) -
        1/(6*10^6) - 4/10^4) := by linarith only [hq', h]
  change (((A*B*pairInterp ql v : ℕ):ℝ) - (A:ℝ)*B*401000000) / 10^38 ≤ _
  rw [Nat.cast_mul, Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left hbase (show 0 ≤ (A:ℝ)*B by positivity)]

variable {mass moment : ℕ → ℕ}

theorem pairGross_spec (H : Law μ)
    (hq : ∀ j ≤ 18000, (ql j : ℝ) ≤ q μ (j/2000) * 10^12)
    (hi : 4000 ≤ i) (hi' : i < 9000)
    (hm : ∀ j ∈ range 100, 0 < mass j → moment j ≤ 2000*mass j) :
    ((pairGross ql i mass moment : ℝ) - pairDebit mass) / 10^38 ≤
      ∑ j ∈ range 100, ∑ k ∈ range 100,
        ((mass j:ℝ) / 10^13) * ((mass k:ℝ) / 10^13) *
        (q μ ((2*(i:ℝ)+1)/2000 - 2*((moment j:ℝ)/(2000*mass j)) -
          2*((moment k:ℝ)/(2000*mass k))) - 1/(6*10^6) - 4/10^4) := by
  have hdebit : (pairDebit mass : ℝ) =
      ∑ j ∈ range 100, ∑ k ∈ range 100, (mass j:ℝ)*mass k*401000000 := by
    rw [pairDebit_eq]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sum, Nat.cast_ofNat, sq, sum_mul]
    simp_rw [mul_sum, sum_mul]
  rw [hdebit, pairGross_eq, Nat.cast_sum, ← sum_sub_distrib, sum_div]
  refine sum_le_sum fun j hj => ?_
  rw [Nat.cast_sum, ← sum_sub_distrib, sum_div]
  exact sum_le_sum fun k hk => pairStep_spec H hq hi hi' (hm j hj) (hm k hk)

/-- Subtraction in ℕ is valid once the aggregate debit has been covered. -/
theorem pairTotal_spec (H : Law μ)
    (hq : ∀ j ≤ 18000, (ql j : ℝ) ≤ q μ (j/2000) * 10^12)
    (hi : 4000 ≤ i) (hi' : i < 9000)
    (hm : ∀ j ∈ range 100, 0 < mass j → moment j ≤ 2000*mass j)
    (hok : pairValid ql i mass moment = true) :
    (pairTotal ql i mass moment : ℝ) / 10^38 ≤
      ∑ j ∈ range 100, ∑ k ∈ range 100,
        ((mass j:ℝ) / 10^13) * ((mass k:ℝ) / 10^13) *
        (q μ ((2*(i:ℝ)+1)/2000 - 2*((moment j:ℝ)/(2000*mass j)) -
          2*((moment k:ℝ)/(2000*mass k))) - 1/(6*10^6) - 4/10^4) := by
  rw [pairTotal, Nat.cast_sub (of_decide_eq_true hok)]
  exact pairGross_spec H hq hi hi' hm

/-- The exact mesh weight is `(2*i+2001)/10^6`. -/
theorem pairTotal_integral (T : Trial) (g : ℕ → ℕ) {c : ℕ → ℝ}
    (H : Law μ) (hq : ∀ j ≤ 18000, (ql j : ℝ) ≤ q μ (j/2000) * 10^12)
    (hi : 4000 ≤ i) (hi' : i < 9000)
    (hm : ∀ j ∈ range 100, 0 < mass j → moment j ≤ 2000*mass j)
    (hok : pairValid ql i mass moment = true)
    (hg : ∀ j ∈ T.s, g j ∈ range 100)
    (hc : ∀ j ∈ T.s, c (g j) ≤ T.a j ∧ T.b j ≤ c (g j) + 1/100)
    (hw : ∀ j ∈ range 100, T.blockW g j = (mass j:ℝ)/10^13)
    (hx : ∀ j ∈ range 100, T.blockM g j = (moment j:ℝ)/(2000*mass j)) :
    (2*(i:ℝ)+2001) * (pairTotal ql i mass moment : ℝ) / 10^44 ≤
      ∫ u in (i:ℝ)/1000..((i:ℝ)+1)/1000, 2*(u+1)*T.K μ u := by
  let b := (i:ℝ)/1000
  have hb : 4 ≤ b := by
    unfold b
    have hiR : (4000:ℝ) ≤ i := by exact_mod_cast hi
    linarith
  have hcell := T.K_block_lower g H hg hc hb (show (0:ℝ) < 1/1000 by norm_num)
  have hscale : (b+1/1000+1)^2-(b+1)^2 = (2*(i:ℝ)+2001) / 10^6 := by
    unfold b
    ring
  rw [show ((i:ℝ)+1)/1000 = b+1/1000 by unfold b; ring]
  refine le_trans ?_ hcell
  rw [hscale, show b+1/1000/2 = (2*(i:ℝ)+1)/2000 by unfold b; ring,
    show (1/1000:ℝ)^2/6 = 1/(6*10^6) by norm_num,
    show 4*(1/100:ℝ)^2 = 4/10^4 by norm_num]
  rw [show (2*(i:ℝ)+2001) * (pairTotal ql i mass moment : ℝ) / 10^44 =
    (2*(i:ℝ)+2001)/10^6 * ((pairTotal ql i mass moment : ℝ) / 10^38) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (pairTotal_spec H hq hi hi' hm hok).trans_eq ?_
  refine sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  rw [hw j hj, hw k hk, hx j hj, hx k hk]

end TwoSieve.Grid
