import GridLookup
import GridFullData

namespace TwoSieve.Grid
open Packed

def scaledDen : Nat := 1600000000000000

def roundOut (k : Nat) (t : Bounds) : Bounds :=
  (t.1 * (k*k) / scaledDen, up (t.2 * (k*k)) scaledDen)

private def checkPair (j : Nat) : Bool :=
  qTable j == roundOut (20*j) (read GridFull.blocks (20*j))

set_option maxHeartbeats 100000000
set_option maxRecDepth 50000

private theorem first : Certifies checkPair 0 10000 := certify (by decide +kernel)
private theorem second : Certifies checkPair 10000 20000 := certify (by decide +kernel)
private theorem third : Certifies checkPair 20000 30000 := certify (by decide +kernel)
private theorem fourth : Certifies checkPair 30000 40000 := certify (by decide +kernel)
private theorem fifth : Certifies checkPair 40000 50000 := certify (by decide +kernel)
private theorem sixth : Certifies checkPair 50000 58001 := certify (by decide +kernel)

theorem qTable_matches {j : Nat} (hj : j ≤ 58000) :
    qTable j = roundOut (20*j) (read GridFull.blocks (20*j)) := by
  apply beq_iff_eq.mp
  change checkPair j = true
  have hs := ((first.join second).join (third.join fourth)).join (fifth.join sixth)
  exact hs j (Nat.zero_le _) (Nat.lt_succ_of_le hj)

end TwoSieve.Grid
