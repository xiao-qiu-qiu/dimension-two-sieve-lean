import GridRound
import Row20Data
import Row19Data

namespace TwoSieve.Grid.Row20
open Rows Packed MeasureTheory

set_option maxHeartbeats 200000000
set_option maxRecDepth 50000

private def flag := (unionMark (unionMark (unionMark (mark 4800 4824) (unionMark (mark 4824 4848) (mark 4848 4872))) (unionMark (mark 4872 4896) (unionMark (mark 4896 4920) (mark 4920 4944)))) (unionMark (unionMark (mark 4944 4968) (unionMark (mark 4968 4992) (mark 4992 5016))) (unionMark (unionMark (mark 5016 5040) (mark 5040 5064)) (unionMark (mark 5064 5088) (mark 5088 5100)))))

private theorem rates : checkRates (readF Row19.data) tape = true := by
  decide +kernel

private theorem group0 : checkGroup (readF Row19.data) (readB data) tape
    4800 4824 weight0 589 = true := by decide +kernel

private theorem group1 : checkGroup (readF Row19.data) (readB data) tape
    4824 4848 weight1 613 = true := by decide +kernel

private theorem group2 : checkGroup (readF Row19.data) (readB data) tape
    4848 4872 weight2 637 = true := by decide +kernel

private theorem group3 : checkGroup (readF Row19.data) (readB data) tape
    4872 4896 weight3 661 = true := by decide +kernel

private theorem group4 : checkGroup (readF Row19.data) (readB data) tape
    4896 4920 weight4 685 = true := by decide +kernel

private theorem group5 : checkGroup (readF Row19.data) (readB data) tape
    4920 4944 weight5 709 = true := by decide +kernel

private theorem group6 : checkGroup (readF Row19.data) (readB data) tape
    4944 4968 weight6 733 = true := by decide +kernel

private theorem group7 : checkGroup (readF Row19.data) (readB data) tape
    4968 4992 weight7 757 = true := by decide +kernel

private theorem group8 : checkGroup (readF Row19.data) (readB data) tape
    4992 5016 weight8 781 = true := by decide +kernel

private theorem group9 : checkGroup (readF Row19.data) (readB data) tape
    5016 5040 weight9 805 = true := by decide +kernel

private theorem group10 : checkGroup (readF Row19.data) (readB data) tape
    5040 5064 weight10 829 = true := by decide +kernel

private theorem group11 : checkGroup (readF Row19.data) (readB data) tape
    5064 5088 weight11 853 = true := by decide +kernel

private theorem group12 : checkGroup (readF Row19.data) (readB data) tape
    5088 5100 weight12 877 = true := by decide +kernel

private def base := ordinary Row19.data data flag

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
    (hp : Verified Row19.data) : Verified data := by
  apply step_verified (flag := flag) hq hp top_ok all_rows
  intro ha
  unfold flag
  exact (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group0) (MarkedOK.join (mark_ok hq hp.2 ha rates group1) (mark_ok hq hp.2 ha rates group2))) (MarkedOK.join (mark_ok hq hp.2 ha rates group3) (MarkedOK.join (mark_ok hq hp.2 ha rates group4) (mark_ok hq hp.2 ha rates group5)))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group6) (MarkedOK.join (mark_ok hq hp.2 ha rates group7) (mark_ok hq hp.2 ha rates group8))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group9) (mark_ok hq hp.2 ha rates group10)) (MarkedOK.join (mark_ok hq hp.2 ha rates group11) (mark_ok hq hp.2 ha rates group12)))))

end TwoSieve.Grid.Row20
