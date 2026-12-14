import GridRound
import Row26Data
import Row25Data

namespace TwoSieve.Grid.Row26
open Rows Packed MeasureTheory

set_option maxHeartbeats 200000000
set_option maxRecDepth 50000

private def flag := (unionMark (unionMark (unionMark (unionMark (mark 4235 4252) (unionMark (mark 4252 4271) (mark 4271 4290))) (unionMark (unionMark (mark 4290 4303) (mark 4309 4324)) (unionMark (mark 4330 4347) (mark 4347 4359)))) (unionMark (unionMark (unionMark (mark 4367 4383) (mark 4386 4404)) (unionMark (mark 4404 4418) (mark 4424 4442))) (unionMark (unionMark (mark 4442 4461) (mark 4461 4476)) (unionMark (mark 4482 4499) (mark 4499 4513))))) (unionMark (unionMark (unionMark (mark 4518 4535) (unionMark (mark 4539 4556) (mark 4556 4570))) (unionMark (unionMark (mark 4576 4594) (mark 4594 4613)) (unionMark (mark 4613 4628) (mark 4633 4651)))) (unionMark (unionMark (unionMark (mark 4651 4670) (mark 4670 4686)) (unionMark (mark 4690 4708) (mark 4708 4723))) (unionMark (unionMark (mark 4727 4745) (mark 4747 4765)) (unionMark (mark 4765 4780) (mark 4784 4800))))))

private theorem rates : checkRates (readF Row25.data) tape = true := by
  decide +kernel

private theorem group0 : checkGroup (readF Row25.data) (readB data) tape
    4235 4252 weight0 23 = true := by decide +kernel

private theorem group1 : checkGroup (readF Row25.data) (readB data) tape
    4252 4271 weight1 42 = true := by decide +kernel

private theorem group2 : checkGroup (readF Row25.data) (readB data) tape
    4271 4290 weight2 61 = true := by decide +kernel

private theorem group3 : checkGroup (readF Row25.data) (readB data) tape
    4290 4303 weight3 80 = true := by decide +kernel

private theorem group4 : checkGroup (readF Row25.data) (readB data) tape
    4309 4324 weight4 99 = true := by decide +kernel

private theorem group5 : checkGroup (readF Row25.data) (readB data) tape
    4330 4347 weight5 118 = true := by decide +kernel

private theorem group6 : checkGroup (readF Row25.data) (readB data) tape
    4347 4359 weight6 137 = true := by decide +kernel

private theorem group7 : checkGroup (readF Row25.data) (readB data) tape
    4367 4383 weight7 156 = true := by decide +kernel

private theorem group8 : checkGroup (readF Row25.data) (readB data) tape
    4386 4404 weight8 175 = true := by decide +kernel

private theorem group9 : checkGroup (readF Row25.data) (readB data) tape
    4404 4418 weight9 194 = true := by decide +kernel

private theorem group10 : checkGroup (readF Row25.data) (readB data) tape
    4424 4442 weight10 213 = true := by decide +kernel

private theorem group11 : checkGroup (readF Row25.data) (readB data) tape
    4442 4461 weight11 232 = true := by decide +kernel

private theorem group12 : checkGroup (readF Row25.data) (readB data) tape
    4461 4476 weight12 251 = true := by decide +kernel

private theorem group13 : checkGroup (readF Row25.data) (readB data) tape
    4482 4499 weight13 270 = true := by decide +kernel

private theorem group14 : checkGroup (readF Row25.data) (readB data) tape
    4499 4513 weight14 289 = true := by decide +kernel

private theorem group15 : checkGroup (readF Row25.data) (readB data) tape
    4518 4535 weight15 308 = true := by decide +kernel

private theorem group16 : checkGroup (readF Row25.data) (readB data) tape
    4539 4556 weight16 327 = true := by decide +kernel

private theorem group17 : checkGroup (readF Row25.data) (readB data) tape
    4556 4570 weight17 346 = true := by decide +kernel

private theorem group18 : checkGroup (readF Row25.data) (readB data) tape
    4576 4594 weight18 365 = true := by decide +kernel

private theorem group19 : checkGroup (readF Row25.data) (readB data) tape
    4594 4613 weight19 384 = true := by decide +kernel

private theorem group20 : checkGroup (readF Row25.data) (readB data) tape
    4613 4628 weight20 403 = true := by decide +kernel

private theorem group21 : checkGroup (readF Row25.data) (readB data) tape
    4633 4651 weight21 422 = true := by decide +kernel

private theorem group22 : checkGroup (readF Row25.data) (readB data) tape
    4651 4670 weight22 441 = true := by decide +kernel

private theorem group23 : checkGroup (readF Row25.data) (readB data) tape
    4670 4686 weight23 460 = true := by decide +kernel

private theorem group24 : checkGroup (readF Row25.data) (readB data) tape
    4690 4708 weight24 479 = true := by decide +kernel

private theorem group25 : checkGroup (readF Row25.data) (readB data) tape
    4708 4723 weight25 498 = true := by decide +kernel

private theorem group26 : checkGroup (readF Row25.data) (readB data) tape
    4727 4745 weight26 517 = true := by decide +kernel

private theorem group27 : checkGroup (readF Row25.data) (readB data) tape
    4747 4765 weight27 536 = true := by decide +kernel

private theorem group28 : checkGroup (readF Row25.data) (readB data) tape
    4765 4780 weight28 555 = true := by decide +kernel

private theorem group29 : checkGroup (readF Row25.data) (readB data) tape
    4784 4800 weight29 574 = true := by decide +kernel

private def base := ordinary Row25.data data flag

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
    (hp : Verified Row25.data) : Verified data := by
  apply step_verified (flag := flag) hq hp top_ok all_rows
  intro ha
  unfold flag
  exact (MarkedOK.join (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group0) (MarkedOK.join (mark_ok hq hp.2 ha rates group1) (mark_ok hq hp.2 ha rates group2))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group3) (mark_ok hq hp.2 ha rates group4)) (MarkedOK.join (mark_ok hq hp.2 ha rates group5) (mark_ok hq hp.2 ha rates group6)))) (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group7) (mark_ok hq hp.2 ha rates group8)) (MarkedOK.join (mark_ok hq hp.2 ha rates group9) (mark_ok hq hp.2 ha rates group10))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group11) (mark_ok hq hp.2 ha rates group12)) (MarkedOK.join (mark_ok hq hp.2 ha rates group13) (mark_ok hq hp.2 ha rates group14))))) (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group15) (MarkedOK.join (mark_ok hq hp.2 ha rates group16) (mark_ok hq hp.2 ha rates group17))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group18) (mark_ok hq hp.2 ha rates group19)) (MarkedOK.join (mark_ok hq hp.2 ha rates group20) (mark_ok hq hp.2 ha rates group21)))) (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group22) (mark_ok hq hp.2 ha rates group23)) (MarkedOK.join (mark_ok hq hp.2 ha rates group24) (mark_ok hq hp.2 ha rates group25))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group26) (mark_ok hq hp.2 ha rates group27)) (MarkedOK.join (mark_ok hq hp.2 ha rates group28) (mark_ok hq hp.2 ha rates group29))))))

end TwoSieve.Grid.Row26
