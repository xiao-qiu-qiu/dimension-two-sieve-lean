import GridRound
import Row21Data
import Row20Data

namespace TwoSieve.Grid.Row21
open Rows Packed MeasureTheory

set_option maxHeartbeats 200000000
set_option maxRecDepth 50000

private def flag := (unionMark (unionMark (unionMark (unionMark (mark 4290 4320) (mark 4320 4350)) (unionMark (mark 4350 4380) (mark 4380 4410))) (unionMark (unionMark (mark 4410 4434) (mark 4441 4470)) (unionMark (mark 4470 4497) (mark 4500 4530)))) (unionMark (unionMark (unionMark (mark 4530 4560) (mark 4560 4590)) (unionMark (mark 4590 4620) (mark 4620 4649))) (unionMark (unionMark (mark 4650 4680) (mark 4680 4709)) (unionMark (mark 4710 4740) (unionMark (mark 4740 4770) (mark 4770 4798))))))

private theorem rates : checkRates (readF Row20.data) tape = true := by
  decide +kernel

private theorem group0 : checkGroup (readF Row20.data) (readB data) tape
    4290 4320 weight0 79 = true := by decide +kernel

private theorem group1 : checkGroup (readF Row20.data) (readB data) tape
    4320 4350 weight1 109 = true := by decide +kernel

private theorem group2 : checkGroup (readF Row20.data) (readB data) tape
    4350 4380 weight2 139 = true := by decide +kernel

private theorem group3 : checkGroup (readF Row20.data) (readB data) tape
    4380 4410 weight3 169 = true := by decide +kernel

private theorem group4 : checkGroup (readF Row20.data) (readB data) tape
    4410 4434 weight4 199 = true := by decide +kernel

private theorem group5 : checkGroup (readF Row20.data) (readB data) tape
    4441 4470 weight5 229 = true := by decide +kernel

private theorem group6 : checkGroup (readF Row20.data) (readB data) tape
    4470 4497 weight6 259 = true := by decide +kernel

private theorem group7 : checkGroup (readF Row20.data) (readB data) tape
    4500 4530 weight7 289 = true := by decide +kernel

private theorem group8 : checkGroup (readF Row20.data) (readB data) tape
    4530 4560 weight8 319 = true := by decide +kernel

private theorem group9 : checkGroup (readF Row20.data) (readB data) tape
    4560 4590 weight9 349 = true := by decide +kernel

private theorem group10 : checkGroup (readF Row20.data) (readB data) tape
    4590 4620 weight10 379 = true := by decide +kernel

private theorem group11 : checkGroup (readF Row20.data) (readB data) tape
    4620 4649 weight11 409 = true := by decide +kernel

private theorem group12 : checkGroup (readF Row20.data) (readB data) tape
    4650 4680 weight12 439 = true := by decide +kernel

private theorem group13 : checkGroup (readF Row20.data) (readB data) tape
    4680 4709 weight13 469 = true := by decide +kernel

private theorem group14 : checkGroup (readF Row20.data) (readB data) tape
    4710 4740 weight14 499 = true := by decide +kernel

private theorem group15 : checkGroup (readF Row20.data) (readB data) tape
    4740 4770 weight15 529 = true := by decide +kernel

private theorem group16 : checkGroup (readF Row20.data) (readB data) tape
    4770 4798 weight16 559 = true := by decide +kernel

private def base := ordinary Row20.data data flag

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
    (hp : Verified Row20.data) : Verified data := by
  apply step_verified (flag := flag) hq hp top_ok all_rows
  intro ha
  unfold flag
  exact (MarkedOK.join (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group0) (mark_ok hq hp.2 ha rates group1)) (MarkedOK.join (mark_ok hq hp.2 ha rates group2) (mark_ok hq hp.2 ha rates group3))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group4) (mark_ok hq hp.2 ha rates group5)) (MarkedOK.join (mark_ok hq hp.2 ha rates group6) (mark_ok hq hp.2 ha rates group7)))) (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group8) (mark_ok hq hp.2 ha rates group9)) (MarkedOK.join (mark_ok hq hp.2 ha rates group10) (mark_ok hq hp.2 ha rates group11))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group12) (mark_ok hq hp.2 ha rates group13)) (MarkedOK.join (mark_ok hq hp.2 ha rates group14) (MarkedOK.join (mark_ok hq hp.2 ha rates group15) (mark_ok hq hp.2 ha rates group16))))))

end TwoSieve.Grid.Row21
