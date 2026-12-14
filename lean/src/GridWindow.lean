import GridDot

/-! Recover sliding packed windows by extracting from two adjacent blocks. -/
namespace TwoSieve.Grid
open Finset

def window (T : ℕ → ℕ) (i : ℕ) : ℕ :=
  ((T (i/1000) + (T (i/1000+1) <<< 192000)) >>> (192*(i%1000+1))) % (2^192000)

def qWindow (T : ℕ → ℕ → ℕ) (i : ℕ) : ℕ :=
  let U := T (i%10)
  let k := i/10
  ((U (k/401) + (U (k/401+1) <<< 64160)) >>> (160*(k%401+1))) % (2^64160)

private def chunk (B : ℕ) (f : ℕ → ℕ) (offset len : ℕ) :=
  ∑ j ∈ range len, f (offset+j)*B^j

private lemma chunk_add (B : ℕ) (f : ℕ → ℕ) (s m n : ℕ) :
    chunk B f s (m+n) = chunk B f s m + B^m * chunk B f (s+m) n := by
  unfold chunk
  rw [sum_range_add, mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [pow_add, ← add_assoc]
  ring

private lemma chunk_lt {B s n : ℕ} {f : ℕ → ℕ}
    (h : ∀ j < n, f (s+j) < B) : chunk B f s n < B^n := by
  induction n with
  | zero => simp [chunk]
  | succ n ih =>
    have hn := h n (Nat.lt_succ_self n)
    have hl := ih (fun j hj => h j (by omega))
    have hm := Nat.mul_le_mul_right (B^n) (show f (s+n)+1 ≤ B from hn)
    rw [add_mul, one_mul] at hm
    unfold chunk at hl ⊢
    rw [sum_range_succ, pow_succ']
    omega

private lemma extract_chunk {B s n r : ℕ} {f : ℕ → ℕ} (hb : 0 < B) (hr : r ≤ n)
    (h : ∀ j < r+n, f (s+j) < B) :
    (chunk B f s n + B^n * chunk B f (s+n) n) / B^r % B^n =
      chunk B f (s+r) n := by
  have hl : chunk B f s r < B^r := chunk_lt (fun j hj => h j (by omega))
  have hm : chunk B f (s+r) n < B^n := by
    apply chunk_lt
    intro j hj
    rw [add_assoc]
    exact h (r+j) (by omega)
  rw [← chunk_add, show n+n = r+(n+(n-r)) by omega, chunk_add, chunk_add B f (s+r),
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hl, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]

private def padded (n : ℕ) (g : ℕ → ℕ) (j : ℕ) :=
  if j < n then 0 else g (j-n)

private lemma table_window {g T : ℕ → ℕ} {n i width : ℕ} (hn : 0 < n)
    (hi : n ≤ i+1) (hb : ∀ j ≤ i, g j < 2^width)
    (ht : ∀ k ≤ i/n, T (k+1) = chunk (2^width) g (n*k) n) (hz : T 0 = 0) :
    ((T (i/n) + (T (i/n+1) <<< (width*n))) >>> (width*(i%n+1))) % (2^(width*n)) =
      chunk (2^width) g (i+1-n) n := by
  let f := padded n g
  have hp (s : ℕ) (hs : n ≤ s) : chunk (2^width) f s n = chunk (2^width) g (s-n) n := by
    unfold chunk
    refine sum_congr rfl fun j _ => ?_
    rw [show f (s+j) = g (s-n+j) by
      unfold f padded
      rw [ite_eq_right (by omega), show s+j-n = s-n+j by omega]]
  have hT (k : ℕ) (hk : k ≤ i/n+1) : T k = chunk (2^width) f (n*k) n := by
    cases k with
    | zero =>
      rw [hz, mul_zero, chunk]
      refine (sum_eq_zero fun j hj => ?_).symm
      simp [f, padded, mem_range.mp hj]
    | succ k =>
      rw [ht k (by omega), Nat.mul_succ, hp _ (by omega), Nat.add_sub_cancel]
  have hsplit : n*(i/n)+(i%n+1) = i+1 := by rw [← add_assoc, Nat.div_add_mod]
  have hcut : i%n+1 ≤ n := Nat.mod_lt i hn
  have hf : ∀ j < i%n+1+n, f (n*(i/n)+j) < 2^width := by
    intro j hj
    unfold f padded
    split
    · positivity
    · exact hb _ (by omega)
  rw [hT _ (by omega), hT _ le_rfl, Nat.mul_succ, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
    pow_mul, pow_mul, mul_comm (chunk _ _ _ _ : ℕ) ((2^width)^n),
    extract_chunk (by positivity) hcut hf, hsplit, hp _ hi]

private lemma reversed_chunk (g : ℕ → ℕ) (i : ℕ) (hi : 999 ≤ i) :
    reversed g i = chunk (2^192) g (i+1-1000) 1000 := by
  rw [reversed, fastSum_eq, ← sum_range_reflect (fun j => g (i-j) <<< (192*(999-j))) 1000]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  change g (i-(999-j)) <<< (192*(999-(999-j))) = _
  rw [Nat.sub_sub_self (by omega), show i-(999-j) = i+1-1000+j by omega,
    Nat.shiftLeft_eq, pow_mul]

theorem window_eq {g T : ℕ → ℕ} {i : ℕ} (hi : 999 ≤ i)
    (hb : ∀ j, j < 1000*(i/1000+1) → g j < 2^192)
    (ht : ∀ k, k ≤ i/1000 → T (k+1) = reversed g (1000*k+999)) (hz : T 0 = 0) :
    window T i = reversed g i := by
  rw [reversed_chunk g i hi, window, show 192000 = 192*1000 by decide]
  refine table_window (T := T) (g := g) (width := 192) (n := 1000) (i := i)
    (by decide) (by omega)
    (fun j hj => hb j (by omega)) ?_ hz
  intro k hk
  rw [ht k hk, reversed_chunk _ _ (by omega), show 1000*k+999+1-1000 = 1000*k by omega]

private lemma fastQ_chunk (ql : ℕ → ℕ) (r m : ℕ) (h : 400 ≤ m) :
    fastQ ql (10*m+r) = chunk (2^160) (fun j => ql (2*(10*j+r)+1)) (m+1-401) 401 := by
  rw [fastQ, fastSum_eq]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [Nat.shiftLeft_eq, pow_mul,
    show 2*(10*m+r)+1-20*(400-j) = 2*(10*(m+1-401+j)+r)+1 by omega]

theorem qWindow_eq {ql : ℕ → ℕ} {T : ℕ → ℕ → ℕ} {i : ℕ} (hi : 4000 ≤ i)
    (hb : ∀ j ≤ 2*i+1, ql j < 2^160)
    (ht : ∀ k ≤ i/10/401, T (i%10) (k+1) = fastQ ql (10*(401*k+400)+i%10))
    (hz : T (i%10) 0 = 0) : qWindow T i = fastQ ql i := by
  have hr := fastQ_chunk ql (i%10) (i/10) (by omega)
  rw [Nat.div_add_mod] at hr
  rw [hr, qWindow, show 64160 = 160*401 by decide]
  refine table_window (T := T (i%10)) (g := fun j => ql (2*(10*j+i%10)+1))
    (width := 160) (n := 401) (i := i/10) (by decide) (by omega)
    (fun j hj => hb _ (by omega)) ?_ hz
  intro k hk
  rw [ht k hk, fastQ_chunk _ _ _ (by omega),
    show 401*k+400+1-401 = 401*k by omega]

end TwoSieve.Grid
