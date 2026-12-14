import GridPacked
import GridCoarseData

namespace TwoSieve.Grid

/-- Each block stores 200 pairs, low 64 bits first, in increasing index order. -/
def qBlock (b : Nat) : Nat := GridCoarse.blocks b

/-- Lower and upper bounds in trillionths, valid for `0 ≤ j ≤ 58000`. -/
def qTable (j : Nat) : Bounds := Packed.unpack (qBlock (j / 200)) (j % 200)

/-- Contiguous slice starting at `first`, in increasing order. -/
def qSegment (first count : Nat) : List Bounds :=
  (List.range count).map fun k => qTable (first+k)

theorem qSegment_length (first count : Nat) : (qSegment first count).length = count := by
  simp [qSegment]

theorem qSegment_get (first count k : Nat) (hk : k < count) :
    (qSegment first count)[k]'(by simpa [qSegment] using hk) = qTable (first+k) := by
  simp [qSegment]

theorem qTable_block (b k : Nat) (hk : k < 200) :
    qTable (200*b+k) = Packed.unpack (qBlock b) k := by
  unfold qTable
  rw [show (200*b+k) / 200 = b by omega, show (200*b+k) % 200 = k by omega]

end TwoSieve.Grid
