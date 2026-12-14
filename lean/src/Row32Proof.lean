import GridRound
import Row32Data
import Row31Data

namespace TwoSieve.Grid.Row32
open Rows Packed MeasureTheory

set_option maxHeartbeats 200000000
set_option maxRecDepth 50000

private def flag := (unionMark (unionMark (unionMark (unionMark (unionMark (mark 5002 5012) (mark 5018 5026)) (unionMark (mark 5032 5040) (mark 5045 5053))) (unionMark (unionMark (mark 5059 5066) (mark 5073 5080)) (unionMark (mark 5086 5093) (unionMark (mark 5100 5107) (mark 5113 5120))))) (unionMark (unionMark (unionMark (mark 5127 5134) (mark 5141 5148)) (unionMark (mark 5155 5161) (mark 5168 5177))) (unionMark (unionMark (mark 5183 5193) (mark 5199 5207)) (unionMark (mark 5211 5224) (unionMark (mark 5224 5234) (mark 5239 5252)))))) (unionMark (unionMark (unionMark (unionMark (mark 5252 5266) (mark 5266 5279)) (unionMark (mark 5282 5294) (mark 5294 5306))) (unionMark (unionMark (mark 5310 5322) (mark 5322 5336)) (unionMark (mark 5336 5350) (unionMark (mark 5350 5364) (mark 5364 5378))))) (unionMark (unionMark (unionMark (mark 5379 5392) (mark 5392 5406)) (unionMark (mark 5406 5420) (mark 5420 5434))) (unionMark (unionMark (mark 5434 5448) (mark 5448 5462)) (unionMark (mark 5462 5476) (unionMark (mark 5476 5490) (mark 5490 5500)))))))

private theorem rates : checkRates (readF Row31.data) tape = true := by
  decide +kernel

private theorem group0 : checkGroup (readF Row31.data) (readB data) tape
    5002 5012 weight0 790 = true := by decide +kernel

private theorem group1 : checkGroup (readF Row31.data) (readB data) tape
    5018 5026 weight1 804 = true := by decide +kernel

private theorem group2 : checkGroup (readF Row31.data) (readB data) tape
    5032 5040 weight2 818 = true := by decide +kernel

private theorem group3 : checkGroup (readF Row31.data) (readB data) tape
    5045 5053 weight3 832 = true := by decide +kernel

private theorem group4 : checkGroup (readF Row31.data) (readB data) tape
    5059 5066 weight4 846 = true := by decide +kernel

private theorem group5 : checkGroup (readF Row31.data) (readB data) tape
    5073 5080 weight5 860 = true := by decide +kernel

private theorem group6 : checkGroup (readF Row31.data) (readB data) tape
    5086 5093 weight6 874 = true := by decide +kernel

private theorem group7 : checkGroup (readF Row31.data) (readB data) tape
    5100 5107 weight7 888 = true := by decide +kernel

private theorem group8 : checkGroup (readF Row31.data) (readB data) tape
    5113 5120 weight8 902 = true := by decide +kernel

private theorem group9 : checkGroup (readF Row31.data) (readB data) tape
    5127 5134 weight9 916 = true := by decide +kernel

private theorem group10 : checkGroup (readF Row31.data) (readB data) tape
    5141 5148 weight10 930 = true := by decide +kernel

private theorem group11 : checkGroup (readF Row31.data) (readB data) tape
    5155 5161 weight11 944 = true := by decide +kernel

private theorem group12 : checkGroup (readF Row31.data) (readB data) tape
    5168 5177 weight12 958 = true := by decide +kernel

private theorem group13 : checkGroup (readF Row31.data) (readB data) tape
    5183 5193 weight13 972 = true := by decide +kernel

private theorem group14 : checkGroup (readF Row31.data) (readB data) tape
    5199 5207 weight14 986 = true := by decide +kernel

private theorem group15 : checkGroup (readF Row31.data) (readB data) tape
    5211 5224 weight15 1000 = true := by decide +kernel

private theorem group16 : checkGroup (readF Row31.data) (readB data) tape
    5224 5234 weight16 1000 = true := by decide +kernel

private theorem group17 : checkGroup (readF Row31.data) (readB data) tape
    5239 5252 weight17 1000 = true := by decide +kernel

private theorem group18 : checkGroup (readF Row31.data) (readB data) tape
    5252 5266 weight18 1000 = true := by decide +kernel

private theorem group19 : checkGroup (readF Row31.data) (readB data) tape
    5266 5279 weight19 1000 = true := by decide +kernel

private theorem group20 : checkGroup (readF Row31.data) (readB data) tape
    5282 5294 weight20 1000 = true := by decide +kernel

private theorem group21 : checkGroup (readF Row31.data) (readB data) tape
    5294 5306 weight21 1000 = true := by decide +kernel

private theorem group22 : checkGroup (readF Row31.data) (readB data) tape
    5310 5322 weight22 1000 = true := by decide +kernel

private theorem group23 : checkGroup (readF Row31.data) (readB data) tape
    5322 5336 weight23 1000 = true := by decide +kernel

private theorem group24 : checkGroup (readF Row31.data) (readB data) tape
    5336 5350 weight24 1000 = true := by decide +kernel

private theorem group25 : checkGroup (readF Row31.data) (readB data) tape
    5350 5364 weight25 1000 = true := by decide +kernel

private theorem group26 : checkGroup (readF Row31.data) (readB data) tape
    5364 5378 weight26 1000 = true := by decide +kernel

private theorem group27 : checkGroup (readF Row31.data) (readB data) tape
    5379 5392 weight27 1000 = true := by decide +kernel

private theorem group28 : checkGroup (readF Row31.data) (readB data) tape
    5392 5406 weight28 1000 = true := by decide +kernel

private theorem group29 : checkGroup (readF Row31.data) (readB data) tape
    5406 5420 weight29 1000 = true := by decide +kernel

private theorem group30 : checkGroup (readF Row31.data) (readB data) tape
    5420 5434 weight30 1000 = true := by decide +kernel

private theorem group31 : checkGroup (readF Row31.data) (readB data) tape
    5434 5448 weight31 1000 = true := by decide +kernel

private theorem group32 : checkGroup (readF Row31.data) (readB data) tape
    5448 5462 weight32 1000 = true := by decide +kernel

private theorem group33 : checkGroup (readF Row31.data) (readB data) tape
    5462 5476 weight33 1000 = true := by decide +kernel

private theorem group34 : checkGroup (readF Row31.data) (readB data) tape
    5476 5490 weight34 1000 = true := by decide +kernel

private theorem group35 : checkGroup (readF Row31.data) (readB data) tape
    5490 5500 weight35 1000 = true := by decide +kernel

private def base := ordinary Row31.data data flag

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
    (hp : Verified Row31.data) : Verified data := by
  apply step_verified (flag := flag) hq hp top_ok all_rows
  intro ha
  unfold flag
  exact (MarkedOK.join (MarkedOK.join (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group0) (mark_ok hq hp.2 ha rates group1)) (MarkedOK.join (mark_ok hq hp.2 ha rates group2) (mark_ok hq hp.2 ha rates group3))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group4) (mark_ok hq hp.2 ha rates group5)) (MarkedOK.join (mark_ok hq hp.2 ha rates group6) (MarkedOK.join (mark_ok hq hp.2 ha rates group7) (mark_ok hq hp.2 ha rates group8))))) (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group9) (mark_ok hq hp.2 ha rates group10)) (MarkedOK.join (mark_ok hq hp.2 ha rates group11) (mark_ok hq hp.2 ha rates group12))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group13) (mark_ok hq hp.2 ha rates group14)) (MarkedOK.join (mark_ok hq hp.2 ha rates group15) (MarkedOK.join (mark_ok hq hp.2 ha rates group16) (mark_ok hq hp.2 ha rates group17)))))) (MarkedOK.join (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group18) (mark_ok hq hp.2 ha rates group19)) (MarkedOK.join (mark_ok hq hp.2 ha rates group20) (mark_ok hq hp.2 ha rates group21))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group22) (mark_ok hq hp.2 ha rates group23)) (MarkedOK.join (mark_ok hq hp.2 ha rates group24) (MarkedOK.join (mark_ok hq hp.2 ha rates group25) (mark_ok hq hp.2 ha rates group26))))) (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group27) (mark_ok hq hp.2 ha rates group28)) (MarkedOK.join (mark_ok hq hp.2 ha rates group29) (mark_ok hq hp.2 ha rates group30))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group31) (mark_ok hq hp.2 ha rates group32)) (MarkedOK.join (mark_ok hq hp.2 ha rates group33) (MarkedOK.join (mark_ok hq hp.2 ha rates group34) (mark_ok hq hp.2 ha rates group35)))))))

end TwoSieve.Grid.Row32
