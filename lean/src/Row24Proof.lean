import GridRound
import Row24Data
import Row23Data

namespace TwoSieve.Grid.Row24
open Rows Packed MeasureTheory

set_option maxHeartbeats 200000000
set_option maxRecDepth 50000

private def flag := (unionMark (unionMark (unionMark (unionMark (mark 5100 5117) (mark 5117 5134)) (unionMark (mark 5134 5151) (unionMark (mark 5151 5168) (mark 5168 5185)))) (unionMark (unionMark (mark 5185 5202) (mark 5202 5219)) (unionMark (mark 5219 5236) (unionMark (mark 5236 5253) (mark 5253 5270))))) (unionMark (unionMark (unionMark (mark 5270 5287) (mark 5287 5304)) (unionMark (mark 5304 5321) (unionMark (mark 5321 5338) (mark 5338 5355)))) (unionMark (unionMark (mark 5355 5372) (unionMark (mark 5372 5389) (mark 5389 5406))) (unionMark (mark 5406 5423) (unionMark (mark 5423 5440) (mark 5440 5450))))))

private theorem rates : checkRates (readF Row23.data) tape = true := by
  decide +kernel

private theorem group0 : checkGroup (readF Row23.data) (readB data) tape
    5100 5117 weight0 890 = true := by decide +kernel

private theorem group1 : checkGroup (readF Row23.data) (readB data) tape
    5117 5134 weight1 907 = true := by decide +kernel

private theorem group2 : checkGroup (readF Row23.data) (readB data) tape
    5134 5151 weight2 924 = true := by decide +kernel

private theorem group3 : checkGroup (readF Row23.data) (readB data) tape
    5151 5168 weight3 941 = true := by decide +kernel

private theorem group4 : checkGroup (readF Row23.data) (readB data) tape
    5168 5185 weight4 958 = true := by decide +kernel

private theorem group5 : checkGroup (readF Row23.data) (readB data) tape
    5185 5202 weight5 975 = true := by decide +kernel

private theorem group6 : checkGroup (readF Row23.data) (readB data) tape
    5202 5219 weight6 992 = true := by decide +kernel

private theorem group7 : checkGroup (readF Row23.data) (readB data) tape
    5219 5236 weight7 1000 = true := by decide +kernel

private theorem group8 : checkGroup (readF Row23.data) (readB data) tape
    5236 5253 weight8 1000 = true := by decide +kernel

private theorem group9 : checkGroup (readF Row23.data) (readB data) tape
    5253 5270 weight9 1000 = true := by decide +kernel

private theorem group10 : checkGroup (readF Row23.data) (readB data) tape
    5270 5287 weight10 1000 = true := by decide +kernel

private theorem group11 : checkGroup (readF Row23.data) (readB data) tape
    5287 5304 weight11 1000 = true := by decide +kernel

private theorem group12 : checkGroup (readF Row23.data) (readB data) tape
    5304 5321 weight12 1000 = true := by decide +kernel

private theorem group13 : checkGroup (readF Row23.data) (readB data) tape
    5321 5338 weight13 1000 = true := by decide +kernel

private theorem group14 : checkGroup (readF Row23.data) (readB data) tape
    5338 5355 weight14 1000 = true := by decide +kernel

private theorem group15 : checkGroup (readF Row23.data) (readB data) tape
    5355 5372 weight15 1000 = true := by decide +kernel

private theorem group16 : checkGroup (readF Row23.data) (readB data) tape
    5372 5389 weight16 1000 = true := by decide +kernel

private theorem group17 : checkGroup (readF Row23.data) (readB data) tape
    5389 5406 weight17 1000 = true := by decide +kernel

private theorem group18 : checkGroup (readF Row23.data) (readB data) tape
    5406 5423 weight18 1000 = true := by decide +kernel

private theorem group19 : checkGroup (readF Row23.data) (readB data) tape
    5423 5440 weight19 1000 = true := by decide +kernel

private theorem group20 : checkGroup (readF Row23.data) (readB data) tape
    5440 5450 weight20 1000 = true := by decide +kernel

private def base := ordinary Row23.data data flag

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
    (hp : Verified Row23.data) : Verified data := by
  apply step_verified (flag := flag) hq hp top_ok all_rows
  intro ha
  unfold flag
  exact (MarkedOK.join (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group0) (mark_ok hq hp.2 ha rates group1)) (MarkedOK.join (mark_ok hq hp.2 ha rates group2) (MarkedOK.join (mark_ok hq hp.2 ha rates group3) (mark_ok hq hp.2 ha rates group4)))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group5) (mark_ok hq hp.2 ha rates group6)) (MarkedOK.join (mark_ok hq hp.2 ha rates group7) (MarkedOK.join (mark_ok hq hp.2 ha rates group8) (mark_ok hq hp.2 ha rates group9))))) (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group10) (mark_ok hq hp.2 ha rates group11)) (MarkedOK.join (mark_ok hq hp.2 ha rates group12) (MarkedOK.join (mark_ok hq hp.2 ha rates group13) (mark_ok hq hp.2 ha rates group14)))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group15) (MarkedOK.join (mark_ok hq hp.2 ha rates group16) (mark_ok hq hp.2 ha rates group17))) (MarkedOK.join (mark_ok hq hp.2 ha rates group18) (MarkedOK.join (mark_ok hq hp.2 ha rates group19) (mark_ok hq hp.2 ha rates group20))))))

end TwoSieve.Grid.Row24
