import GridRound
import Row28Data
import Row27Data

namespace TwoSieve.Grid.Row28
open Rows Packed MeasureTheory

set_option maxHeartbeats 200000000
set_option maxRecDepth 50000

private def flag := (unionMark (unionMark (unionMark (unionMark (mark 5201 5219) (mark 5229 5242)) (unionMark (mark 5251 5270) (unionMark (mark 5276 5292) (mark 5299 5319)))) (unionMark (unionMark (mark 5320 5342) (mark 5346 5367)) (unionMark (mark 5368 5392) (unionMark (mark 5392 5416) (mark 5416 5440))))) (unionMark (unionMark (unionMark (mark 5440 5464) (mark 5464 5488)) (unionMark (mark 5488 5512) (unionMark (mark 5512 5536) (mark 5536 5560)))) (unionMark (unionMark (mark 5560 5584) (unionMark (mark 5584 5608) (mark 5608 5632))) (unionMark (mark 5632 5656) (unionMark (mark 5656 5680) (mark 5680 5700))))))

private theorem rates : checkRates (readF Row27.data) tape = true := by
  decide +kernel

private theorem group0 : checkGroup (readF Row27.data) (readB data) tape
    5201 5219 weight0 990 = true := by decide +kernel

private theorem group1 : checkGroup (readF Row27.data) (readB data) tape
    5229 5242 weight1 1000 = true := by decide +kernel

private theorem group2 : checkGroup (readF Row27.data) (readB data) tape
    5251 5270 weight2 1000 = true := by decide +kernel

private theorem group3 : checkGroup (readF Row27.data) (readB data) tape
    5276 5292 weight3 1000 = true := by decide +kernel

private theorem group4 : checkGroup (readF Row27.data) (readB data) tape
    5299 5319 weight4 1000 = true := by decide +kernel

private theorem group5 : checkGroup (readF Row27.data) (readB data) tape
    5320 5342 weight5 1000 = true := by decide +kernel

private theorem group6 : checkGroup (readF Row27.data) (readB data) tape
    5346 5367 weight6 1000 = true := by decide +kernel

private theorem group7 : checkGroup (readF Row27.data) (readB data) tape
    5368 5392 weight7 1000 = true := by decide +kernel

private theorem group8 : checkGroup (readF Row27.data) (readB data) tape
    5392 5416 weight8 1000 = true := by decide +kernel

private theorem group9 : checkGroup (readF Row27.data) (readB data) tape
    5416 5440 weight9 1000 = true := by decide +kernel

private theorem group10 : checkGroup (readF Row27.data) (readB data) tape
    5440 5464 weight10 1000 = true := by decide +kernel

private theorem group11 : checkGroup (readF Row27.data) (readB data) tape
    5464 5488 weight11 1000 = true := by decide +kernel

private theorem group12 : checkGroup (readF Row27.data) (readB data) tape
    5488 5512 weight12 1000 = true := by decide +kernel

private theorem group13 : checkGroup (readF Row27.data) (readB data) tape
    5512 5536 weight13 1000 = true := by decide +kernel

private theorem group14 : checkGroup (readF Row27.data) (readB data) tape
    5536 5560 weight14 1000 = true := by decide +kernel

private theorem group15 : checkGroup (readF Row27.data) (readB data) tape
    5560 5584 weight15 1000 = true := by decide +kernel

private theorem group16 : checkGroup (readF Row27.data) (readB data) tape
    5584 5608 weight16 1000 = true := by decide +kernel

private theorem group17 : checkGroup (readF Row27.data) (readB data) tape
    5608 5632 weight17 1000 = true := by decide +kernel

private theorem group18 : checkGroup (readF Row27.data) (readB data) tape
    5632 5656 weight18 1000 = true := by decide +kernel

private theorem group19 : checkGroup (readF Row27.data) (readB data) tape
    5656 5680 weight19 1000 = true := by decide +kernel

private theorem group20 : checkGroup (readF Row27.data) (readB data) tape
    5680 5700 weight20 1000 = true := by decide +kernel

private def base := ordinary Row27.data data flag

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
    (hp : Verified Row27.data) : Verified data := by
  apply step_verified (flag := flag) hq hp top_ok all_rows
  intro ha
  unfold flag
  exact (MarkedOK.join (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group0) (mark_ok hq hp.2 ha rates group1)) (MarkedOK.join (mark_ok hq hp.2 ha rates group2) (MarkedOK.join (mark_ok hq hp.2 ha rates group3) (mark_ok hq hp.2 ha rates group4)))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group5) (mark_ok hq hp.2 ha rates group6)) (MarkedOK.join (mark_ok hq hp.2 ha rates group7) (MarkedOK.join (mark_ok hq hp.2 ha rates group8) (mark_ok hq hp.2 ha rates group9))))) (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group10) (mark_ok hq hp.2 ha rates group11)) (MarkedOK.join (mark_ok hq hp.2 ha rates group12) (MarkedOK.join (mark_ok hq hp.2 ha rates group13) (mark_ok hq hp.2 ha rates group14)))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group15) (MarkedOK.join (mark_ok hq hp.2 ha rates group16) (mark_ok hq hp.2 ha rates group17))) (MarkedOK.join (mark_ok hq hp.2 ha rates group18) (MarkedOK.join (mark_ok hq hp.2 ha rates group19) (mark_ok hq hp.2 ha rates group20))))))

end TwoSieve.Grid.Row28
