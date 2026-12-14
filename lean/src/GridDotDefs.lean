import GridFast

namespace TwoSieve.Grid

def dotPack (a : Nat → Nat) : Nat := fastSum 1000 fun j => a j <<< (192*j)

def reversed (g : Nat → Nat) (i : Nat) : Nat :=
  fastSum 1000 fun j => g (i-j) <<< (192*(999-j))

def dotRead (x y : Nat) : Nat := ((x*y) >>> (192*999)) % (2^192)

end TwoSieve.Grid
