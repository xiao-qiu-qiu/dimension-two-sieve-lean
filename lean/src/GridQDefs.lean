import GridLookup
import GridWindow
import GridQData

namespace TwoSieve.Grid

def qLo (i : ℕ) := (qTable i).1
def qHi (i : ℕ) := (qTable i).2

def lowWindow (i : ℕ) : ℕ :=
  window (QData.low ((2*i-1)%4)) ((2*i-1)/4)

def highWindow (i : ℕ) : ℕ :=
  window (QData.high ((2*i-1)%4)) ((2*i-1)/4)

def pairWindow (i : ℕ) : ℕ := qWindow QData.pair i

end TwoSieve.Grid
