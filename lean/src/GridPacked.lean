import GridStep

/-! A compact random-access trace and a kernel reduction certificate for each span. -/

namespace TwoSieve.Grid.Packed

def unpack (block slot : Nat) : Bounds :=
  let n := block >>> (128 * slot)
  (n % 18446744073709551616, (n >>> 64) % 18446744073709551616)

def half : Nat := 500000000000000000

def read (blocks : Nat → Nat) (k : Nat) : Bounds :=
  if k ≤ 80000 then (1000000000000000000, 1000000000000000000)
  else unpack (blocks (k / 200)) (k % 200)

def checkCell (t : Nat → Bounds) (k : Nat) : Bool :=
  t (k+1) == step k (k-80000) half (t k) (t (k-80000)) (t (k-80000+1))

def scan (test : Nat → Bool) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => test (start+n) && scan test start n

def Certifies (test : Nat → Bool) (start stop : Nat) : Prop :=
  ∀ k, start ≤ k → k < stop → test k = true

theorem certify {test : Nat → Bool} {start stop : Nat}
    (h : scan test start (stop-start) = true) : Certifies test start stop := by
  have hscan (n : Nat) (hn : scan test start n = true) :
      ∀ k, start ≤ k → k < start+n → test k = true := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [scan, Bool.and_eq_true] at hn
      intro k hk hkn
      rcases eq_or_ne k (start+n) with rfl | hne
      · exact hn.1
      exact ih hn.2 k hk (by omega)
  intro k hk he
  exact hscan _ h k hk (by omega)

theorem Certifies.join {test : Nat → Bool} {a b c : Nat}
    (hl : Certifies test a b) (hr : Certifies test b c) : Certifies test a c := by
  intro k ha hc
  rcases lt_or_ge k b with hb | hb
  · exact hl k ha hb
  exact hr k hb hc

theorem valid {blocks : Nat → Nat} {stop : Nat}
    (h : Certifies (checkCell (read blocks)) 80000 stop) :
    ValidTrace 40000 half stop (read blocks) := by
  refine ⟨fun k hk => ?_, fun i hi he => ?_⟩
  · rw [read, ite_eq_left hk]
    rfl
  · exact beq_iff_eq.mp (h i hi he)

end TwoSieve.Grid.Packed
