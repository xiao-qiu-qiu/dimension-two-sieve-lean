import GridRound
import Row25Data
import Row24Data

namespace TwoSieve.Grid.Row25
open Rows Packed MeasureTheory

set_option maxHeartbeats 200000000
set_option maxRecDepth 50000

private def flag := (unionMark (unionMark (unionMark (unionMark (mark 4800 4814) (mark 4814 4828)) (unionMark (mark 4828 4842) (unionMark (mark 4842 4856) (mark 4856 4870)))) (unionMark (unionMark (mark 4870 4884) (unionMark (mark 4884 4898) (mark 4898 4912))) (unionMark (mark 4912 4926) (unionMark (mark 4926 4940) (mark 4940 4954))))) (unionMark (unionMark (unionMark (mark 4954 4968) (mark 4968 4982)) (unionMark (mark 4982 4996) (unionMark (mark 4996 5010) (mark 5010 5024)))) (unionMark (unionMark (mark 5024 5038) (unionMark (mark 5038 5052) (mark 5052 5066))) (unionMark (mark 5066 5080) (unionMark (mark 5080 5094) (mark 5094 5100))))))

private theorem rates : checkRates (readF Row24.data) tape = true := by
  decide +kernel

private theorem group0 : checkGroup (readF Row24.data) (readB data) tape
    4800 4814 weight0 590 = true := by decide +kernel

private theorem group1 : checkGroup (readF Row24.data) (readB data) tape
    4814 4828 weight1 604 = true := by decide +kernel

private theorem group2 : checkGroup (readF Row24.data) (readB data) tape
    4828 4842 weight2 618 = true := by decide +kernel

private theorem group3 : checkGroup (readF Row24.data) (readB data) tape
    4842 4856 weight3 632 = true := by decide +kernel

private theorem group4 : checkGroup (readF Row24.data) (readB data) tape
    4856 4870 weight4 646 = true := by decide +kernel

private theorem group5 : checkGroup (readF Row24.data) (readB data) tape
    4870 4884 weight5 660 = true := by decide +kernel

private theorem group6 : checkGroup (readF Row24.data) (readB data) tape
    4884 4898 weight6 674 = true := by decide +kernel

private theorem group7 : checkGroup (readF Row24.data) (readB data) tape
    4898 4912 weight7 688 = true := by decide +kernel

private theorem group8 : checkGroup (readF Row24.data) (readB data) tape
    4912 4926 weight8 702 = true := by decide +kernel

private theorem group9 : checkGroup (readF Row24.data) (readB data) tape
    4926 4940 weight9 716 = true := by decide +kernel

private theorem group10 : checkGroup (readF Row24.data) (readB data) tape
    4940 4954 weight10 730 = true := by decide +kernel

private theorem group11 : checkGroup (readF Row24.data) (readB data) tape
    4954 4968 weight11 744 = true := by decide +kernel

private theorem group12 : checkGroup (readF Row24.data) (readB data) tape
    4968 4982 weight12 758 = true := by decide +kernel

private theorem group13 : checkGroup (readF Row24.data) (readB data) tape
    4982 4996 weight13 772 = true := by decide +kernel

private theorem group14 : checkGroup (readF Row24.data) (readB data) tape
    4996 5010 weight14 786 = true := by decide +kernel

private theorem group15 : checkGroup (readF Row24.data) (readB data) tape
    5010 5024 weight15 800 = true := by decide +kernel

private theorem group16 : checkGroup (readF Row24.data) (readB data) tape
    5024 5038 weight16 814 = true := by decide +kernel

private theorem group17 : checkGroup (readF Row24.data) (readB data) tape
    5038 5052 weight17 828 = true := by decide +kernel

private theorem group18 : checkGroup (readF Row24.data) (readB data) tape
    5052 5066 weight18 842 = true := by decide +kernel

private theorem group19 : checkGroup (readF Row24.data) (readB data) tape
    5066 5080 weight19 856 = true := by decide +kernel

private theorem group20 : checkGroup (readF Row24.data) (readB data) tape
    5080 5094 weight20 870 = true := by decide +kernel

private theorem group21 : checkGroup (readF Row24.data) (readB data) tape
    5094 5100 weight21 884 = true := by decide +kernel

private def base := ordinary Row24.data data flag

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
    (hp : Verified Row24.data) : Verified data := by
  apply step_verified (flag := flag) hq hp top_ok all_rows
  intro ha
  unfold flag
  exact (MarkedOK.join (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group0) (mark_ok hq hp.2 ha rates group1)) (MarkedOK.join (mark_ok hq hp.2 ha rates group2) (MarkedOK.join (mark_ok hq hp.2 ha rates group3) (mark_ok hq hp.2 ha rates group4)))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group5) (MarkedOK.join (mark_ok hq hp.2 ha rates group6) (mark_ok hq hp.2 ha rates group7))) (MarkedOK.join (mark_ok hq hp.2 ha rates group8) (MarkedOK.join (mark_ok hq hp.2 ha rates group9) (mark_ok hq hp.2 ha rates group10))))) (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group11) (mark_ok hq hp.2 ha rates group12)) (MarkedOK.join (mark_ok hq hp.2 ha rates group13) (MarkedOK.join (mark_ok hq hp.2 ha rates group14) (mark_ok hq hp.2 ha rates group15)))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group16) (MarkedOK.join (mark_ok hq hp.2 ha rates group17) (mark_ok hq hp.2 ha rates group18))) (MarkedOK.join (mark_ok hq hp.2 ha rates group19) (MarkedOK.join (mark_ok hq hp.2 ha rates group20) (mark_ok hq hp.2 ha rates group21))))))

end TwoSieve.Grid.Row25
