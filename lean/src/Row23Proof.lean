import GridRound
import Row23Data
import Row22Data

namespace TwoSieve.Grid.Row23
open Rows Packed MeasureTheory

set_option maxHeartbeats 200000000
set_option maxRecDepth 50000

private def flag := (unionMark (unionMark (unionMark (mark 5450 5488) (unionMark (mark 5488 5526) (mark 5526 5564))) (unionMark (mark 5564 5602) (unionMark (mark 5602 5640) (mark 5640 5678)))) (unionMark (unionMark (mark 5678 5716) (unionMark (mark 5716 5754) (mark 5754 5792))) (unionMark (mark 5792 5830) (unionMark (mark 5830 5868) (mark 5868 5900)))))

private theorem rates : checkRates (readF Row22.data) tape = true := by
  decide +kernel

private theorem group0 : checkGroup (readF Row22.data) (readB data) tape
    5450 5488 weight0 1000 = true := by decide +kernel

private theorem group1 : checkGroup (readF Row22.data) (readB data) tape
    5488 5526 weight1 1000 = true := by decide +kernel

private theorem group2 : checkGroup (readF Row22.data) (readB data) tape
    5526 5564 weight2 1000 = true := by decide +kernel

private theorem group3 : checkGroup (readF Row22.data) (readB data) tape
    5564 5602 weight3 1000 = true := by decide +kernel

private theorem group4 : checkGroup (readF Row22.data) (readB data) tape
    5602 5640 weight4 1000 = true := by decide +kernel

private theorem group5 : checkGroup (readF Row22.data) (readB data) tape
    5640 5678 weight5 1000 = true := by decide +kernel

private theorem group6 : checkGroup (readF Row22.data) (readB data) tape
    5678 5716 weight6 1000 = true := by decide +kernel

private theorem group7 : checkGroup (readF Row22.data) (readB data) tape
    5716 5754 weight7 1000 = true := by decide +kernel

private theorem group8 : checkGroup (readF Row22.data) (readB data) tape
    5754 5792 weight8 1000 = true := by decide +kernel

private theorem group9 : checkGroup (readF Row22.data) (readB data) tape
    5792 5830 weight9 1000 = true := by decide +kernel

private theorem group10 : checkGroup (readF Row22.data) (readB data) tape
    5830 5868 weight10 1000 = true := by decide +kernel

private theorem group11 : checkGroup (readF Row22.data) (readB data) tape
    5868 5900 weight11 1000 = true := by decide +kernel

private def base := ordinary Row22.data data flag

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
    (hp : Verified Row22.data) : Verified data := by
  apply step_verified (flag := flag) hq hp top_ok all_rows
  intro ha
  unfold flag
  exact (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group0) (MarkedOK.join (mark_ok hq hp.2 ha rates group1) (mark_ok hq hp.2 ha rates group2))) (MarkedOK.join (mark_ok hq hp.2 ha rates group3) (MarkedOK.join (mark_ok hq hp.2 ha rates group4) (mark_ok hq hp.2 ha rates group5)))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group6) (MarkedOK.join (mark_ok hq hp.2 ha rates group7) (mark_ok hq hp.2 ha rates group8))) (MarkedOK.join (mark_ok hq hp.2 ha rates group9) (MarkedOK.join (mark_ok hq hp.2 ha rates group10) (mark_ok hq hp.2 ha rates group11)))))

end TwoSieve.Grid.Row23
