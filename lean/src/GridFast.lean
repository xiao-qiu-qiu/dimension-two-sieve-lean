/-! Kronecker substitution for the two-point trial term. -/
namespace TwoSieve.Grid

def fastSum (n : Nat) (f : Nat → Nat) : Nat := Nat.rec 0 (fun j s => s + f j) n

def endWeight (j e : Nat) : Nat :=
  if e = 0 then 9 - 2*(j%5) else 2*(j%5)+1

def fastA (w : Nat → Nat) : Nat :=
  fastSum 1000 fun j =>
    w j * (endWeight j 0 + (endWeight j 1 <<< 160)) <<< (160 * (j/5))

def fastQ (ql : Nat → Nat) (i : Nat) : Nat :=
  fastSum 401 fun l => ql (2*i+1 - 20*(400-l)) <<< (160*l)

def fastGross (ql w : Nat → Nat) (i : Nat) : Nat :=
  let a := fastA w
  ((a*a*fastQ ql i) >>> 64000) % (2^160)

def fastDebit (w : Nat → Nat) : Nat := (fastSum 1000 w)^2 * 10500000000

def fastValid (ql w : Nat → Nat) (i : Nat) : Bool :=
  decide (fastDebit w ≤ fastGross ql w i)

def fastTotal (ql w : Nat → Nat) (i : Nat) : Nat :=
  (fastGross ql w i - fastDebit w) / 100

end TwoSieve.Grid
