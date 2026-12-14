import GridStep
import GridFourData

namespace TwoSieve.Grid

def halfScale : ℕ := 500000000000000000
def start : Bounds := (2*halfScale, 2*halfScale)

/-- On [2,4] both delayed samples lie in the known initial interval. -/
def advance (offset : ℕ) (initial : Bounds) : ℕ → Bounds
  | 0 => initial
  | j+1 => step (80000 + (offset + j)) (offset+j) halfScale (advance offset initial j) start start

theorem advance_add (i : ℕ) (x : Bounds) (a b : ℕ) :
    advance i x (a+b) = advance (i+a) (advance i x a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc, advance, ih, advance, Nat.add_assoc i a b]

def check (target : Bounds) (i : ℕ) (x : Bounds) : List Bounds → Bool
  | [] => x == target
  | y :: ys => (advance i x stride == y) && check target (i + stride) y ys

theorem check_sound (target : Bounds) (i : ℕ) (x : Bounds) (xs : List Bounds)
    (h : check target i x xs = true) : advance i x (stride * xs.length) = target := by
  induction xs generalizing i x with
  | nil => simpa [check, advance] using h
  | cons y ys ih =>
    simp only [check, Bool.and_eq_true, beq_iff_eq] at h
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm, advance_add, h.1]
    exact ih _ _ h.2

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 50000 in
private theorem verified : check (863705638801944444, 863705638919211785) 0 start endpoints = true := by
  decide +kernel

theorem four_endpoint : advance 0 start 80000 = (863705638801944444, 863705638919211785) := by
  have hn : stride * endpoints.length = 80000 := by decide +kernel
  rw [← hn]
  exact check_sound _ _ _ _ verified

def initialTrace (i : ℕ) := advance 0 start (i-80000)

theorem initialTrace_valid : ValidTrace 40000 halfScale 160000 initialTrace := by
  have init (k : ℕ) (hk : k ≤ 2*40000) : initialTrace k = start := by
    unfold initialTrace
    rw [Nat.sub_eq_zero_of_le hk]
    rfl
  refine ⟨init, ?_⟩
  intro i hi he
  rw [init (i-2*40000) (by omega), init (i-2*40000+1) (by omega)]
  unfold initialTrace
  rw [show i+1-80000 = i-80000+1 by omega, advance, Nat.zero_add,
    show 80000 + (i-80000) = i by omega]

end TwoSieve.Grid
