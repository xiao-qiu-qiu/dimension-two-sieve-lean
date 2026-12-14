import GridRound
import Row27Data
import Row26Data

namespace TwoSieve.Grid.Row27
open Rows Packed MeasureTheory

set_option maxHeartbeats 200000000
set_option maxRecDepth 50000

private def flag := (unionMark (unionMark (unionMark (unionMark (mark 5700 5748) (mark 5748 5796)) (unionMark (mark 5796 5844) (mark 5844 5892))) (unionMark (unionMark (mark 5892 5940) (mark 5940 5988)) (unionMark (mark 5988 6036) (unionMark (mark 6036 6084) (mark 6084 6132))))) (unionMark (unionMark (unionMark (mark 6132 6180) (mark 6180 6228)) (unionMark (mark 6228 6276) (unionMark (mark 6276 6324) (mark 6324 6372)))) (unionMark (unionMark (mark 6372 6420) (mark 6420 6468)) (unionMark (mark 6468 6516) (unionMark (mark 6516 6564) (mark 6564 6600))))))

private theorem rates : checkRates (readF Row26.data) tape = true := by
  decide +kernel

private theorem group0 : checkGroup (readF Row26.data) (readB data) tape
    5700 5748 weight0 1000 = true := by decide +kernel

private theorem group1 : checkGroup (readF Row26.data) (readB data) tape
    5748 5796 weight1 1000 = true := by decide +kernel

private theorem group2 : checkGroup (readF Row26.data) (readB data) tape
    5796 5844 weight2 1000 = true := by decide +kernel

private theorem group3 : checkGroup (readF Row26.data) (readB data) tape
    5844 5892 weight3 1000 = true := by decide +kernel

private theorem group4 : checkGroup (readF Row26.data) (readB data) tape
    5892 5940 weight4 1000 = true := by decide +kernel

private theorem group5 : checkGroup (readF Row26.data) (readB data) tape
    5940 5988 weight5 1000 = true := by decide +kernel

private theorem group6 : checkGroup (readF Row26.data) (readB data) tape
    5988 6036 weight6 1000 = true := by decide +kernel

private theorem group7 : checkGroup (readF Row26.data) (readB data) tape
    6036 6084 weight7 1000 = true := by decide +kernel

private theorem group8 : checkGroup (readF Row26.data) (readB data) tape
    6084 6132 weight8 1000 = true := by decide +kernel

private theorem group9 : checkGroup (readF Row26.data) (readB data) tape
    6132 6180 weight9 1000 = true := by decide +kernel

private theorem group10 : checkGroup (readF Row26.data) (readB data) tape
    6180 6228 weight10 1000 = true := by decide +kernel

private theorem group11 : checkGroup (readF Row26.data) (readB data) tape
    6228 6276 weight11 1000 = true := by decide +kernel

private theorem group12 : checkGroup (readF Row26.data) (readB data) tape
    6276 6324 weight12 1000 = true := by decide +kernel

private theorem group13 : checkGroup (readF Row26.data) (readB data) tape
    6324 6372 weight13 1000 = true := by decide +kernel

private theorem group14 : checkGroup (readF Row26.data) (readB data) tape
    6372 6420 weight14 1000 = true := by decide +kernel

private theorem group15 : checkGroup (readF Row26.data) (readB data) tape
    6420 6468 weight15 1000 = true := by decide +kernel

private theorem group16 : checkGroup (readF Row26.data) (readB data) tape
    6468 6516 weight16 1000 = true := by decide +kernel

private theorem group17 : checkGroup (readF Row26.data) (readB data) tape
    6516 6564 weight17 1000 = true := by decide +kernel

private theorem group18 : checkGroup (readF Row26.data) (readB data) tape
    6564 6600 weight18 1000 = true := by decide +kernel

private def base := ordinary Row26.data data flag

private theorem top_ok : top data = true := by decide +kernel

private theorem at0 : Certifies base 0 1000 :=
  certify (by decide +kernel)

private theorem at1000 : Certifies base 1000 2000 :=
  certify (by decide +kernel)

private theorem at2000 : Certifies base 2000 3000 :=
  certify (by decide +kernel)

private theorem at3000 : Certifies base 3000 4000 :=
  certify (by decide +kernel)

private theorem at4000 : Certifies base 4000 5000 :=
  certify (by decide +kernel)

private theorem at5000 : Certifies base 5000 6000 :=
  certify (by decide +kernel)

private theorem at6000 : Certifies base 6000 7000 :=
  certify (by decide +kernel)

private theorem at7000 : Certifies base 7000 8000 :=
  certify (by decide +kernel)

private theorem at8000 : Certifies base 8000 9000 :=
  certify (by decide +kernel)

private theorem at9000 : Certifies base 9000 10000 :=
  certify (by decide +kernel)

private theorem at10000 : Certifies base 10000 11000 :=
  certify (by decide +kernel)

private theorem at11000 : Certifies base 11000 12000 :=
  certify (by decide +kernel)

private theorem at12000 : Certifies base 12000 13000 :=
  certify (by decide +kernel)

private theorem at13000 : Certifies base 13000 14000 :=
  certify (by decide +kernel)

private theorem at14000 : Certifies base 14000 15000 :=
  certify (by decide +kernel)

private theorem at15000 : Certifies base 15000 16000 :=
  certify (by decide +kernel)

private theorem at16000 : Certifies base 16000 17000 :=
  certify (by decide +kernel)

private theorem at17000 : Certifies base 17000 18000 :=
  certify (by decide +kernel)

private theorem at18000 : Certifies base 18000 19000 :=
  certify (by decide +kernel)

private theorem at19000 : Certifies base 19000 20000 :=
  certify (by decide +kernel)

private theorem at20000 : Certifies base 20000 21000 :=
  certify (by decide +kernel)

private theorem at21000 : Certifies base 21000 22000 :=
  certify (by decide +kernel)

private theorem at22000 : Certifies base 22000 23000 :=
  certify (by decide +kernel)

private theorem at23000 : Certifies base 23000 24000 :=
  certify (by decide +kernel)

private theorem at24000 : Certifies base 24000 25000 :=
  certify (by decide +kernel)

private theorem at25000 : Certifies base 25000 26000 :=
  certify (by decide +kernel)

private theorem at26000 : Certifies base 26000 27000 :=
  certify (by decide +kernel)

private theorem at27000 : Certifies base 27000 28000 :=
  certify (by decide +kernel)

private theorem at28000 : Certifies base 28000 29000 :=
  certify (by decide +kernel)

private theorem at29000 : Certifies base 29000 30000 :=
  certify (by decide +kernel)

private theorem all_rows : Certifies base 0 30000 :=
  (Certifies.join (Certifies.join (Certifies.join (Certifies.join at0 (Certifies.join at1000 at2000)) (Certifies.join (Certifies.join at3000 at4000) (Certifies.join at5000 at6000))) (Certifies.join (Certifies.join (Certifies.join at7000 at8000) (Certifies.join at9000 at10000)) (Certifies.join (Certifies.join at11000 at12000) (Certifies.join at13000 at14000)))) (Certifies.join (Certifies.join (Certifies.join at15000 (Certifies.join at16000 at17000)) (Certifies.join (Certifies.join at18000 at19000) (Certifies.join at20000 at21000))) (Certifies.join (Certifies.join (Certifies.join at22000 at23000) (Certifies.join at24000 at25000)) (Certifies.join (Certifies.join at26000 at27000) (Certifies.join at28000 at29000)))))

theorem checked {μ : Measure ℝ} (hq : QBounds μ)
    (hp : Verified Row26.data) : Verified data := by
  apply step_verified (flag := flag) hq hp top_ok all_rows
  intro ha
  unfold flag
  exact (MarkedOK.join (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group0) (mark_ok hq hp.2 ha rates group1)) (MarkedOK.join (mark_ok hq hp.2 ha rates group2) (mark_ok hq hp.2 ha rates group3))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group4) (mark_ok hq hp.2 ha rates group5)) (MarkedOK.join (mark_ok hq hp.2 ha rates group6) (MarkedOK.join (mark_ok hq hp.2 ha rates group7) (mark_ok hq hp.2 ha rates group8))))) (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group9) (mark_ok hq hp.2 ha rates group10)) (MarkedOK.join (mark_ok hq hp.2 ha rates group11) (MarkedOK.join (mark_ok hq hp.2 ha rates group12) (mark_ok hq hp.2 ha rates group13)))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group14) (mark_ok hq hp.2 ha rates group15)) (MarkedOK.join (mark_ok hq hp.2 ha rates group16) (MarkedOK.join (mark_ok hq hp.2 ha rates group17) (mark_ok hq hp.2 ha rates group18))))))

end TwoSieve.Grid.Row27
