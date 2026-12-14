import GridRound
import Row33Data
import Row32Data

namespace TwoSieve.Grid.Row33
open Rows Packed MeasureTheory

set_option maxHeartbeats 200000000
set_option maxRecDepth 50000

private def flag := (unionMark (unionMark (unionMark (unionMark (unionMark (mark 4238 4240) (unionMark (mark 4251 4255) (mark 4264 4272))) (unionMark (mark 4278 4286) (unionMark (mark 4292 4296) (mark 4305 4312)))) (unionMark (unionMark (mark 4319 4326) (unionMark (mark 4334 4339) (mark 4346 4353))) (unionMark (unionMark (mark 4360 4366) (mark 4375 4380)) (unionMark (mark 4388 4393) (mark 4401 4407))))) (unionMark (unionMark (unionMark (mark 4419 4426) (unionMark (mark 4433 4441) (mark 4447 4455))) (unionMark (unionMark (mark 4461 4466) (mark 4474 4481)) (unionMark (mark 4488 4495) (mark 4501 4508)))) (unionMark (unionMark (mark 4515 4521) (unionMark (mark 4528 4535) (mark 4544 4548))) (unionMark (unionMark (mark 4556 4562) (mark 4570 4576)) (unionMark (mark 4585 4590) (mark 4600 4610)))))) (unionMark (unionMark (unionMark (unionMark (mark 4615 4620) (unionMark (mark 4629 4636) (mark 4643 4650))) (unionMark (unionMark (mark 4656 4663) (mark 4670 4676)) (unionMark (mark 4683 4690) (mark 4697 4704)))) (unionMark (unionMark (mark 4710 4717) (unionMark (mark 4724 4731) (mark 4738 4744))) (unionMark (unionMark (mark 4753 4758) (mark 4765 4773)) (unionMark (mark 4781 4788) (mark 4797 4803))))) (unionMark (unionMark (unionMark (mark 4811 4817) (unionMark (mark 4824 4831) (mark 4838 4845))) (unionMark (unionMark (mark 4852 4859) (mark 4865 4872)) (unionMark (mark 4879 4886) (mark 4892 4899)))) (unionMark (unionMark (mark 4906 4913) (unionMark (mark 4920 4926) (mark 4934 4940))) (unionMark (unionMark (mark 4948 4956) (mark 4963 4971)) (unionMark (mark 4979 4985) (mark 4991 4999)))))))

private theorem rates : checkRates (readF Row32.data) tape = true := by
  decide +kernel

private theorem group0 : checkGroup (readF Row32.data) (readB data) tape
    4238 4240 weight0 23 = true := by decide +kernel

private theorem group1 : checkGroup (readF Row32.data) (readB data) tape
    4251 4255 weight1 37 = true := by decide +kernel

private theorem group2 : checkGroup (readF Row32.data) (readB data) tape
    4264 4272 weight2 51 = true := by decide +kernel

private theorem group3 : checkGroup (readF Row32.data) (readB data) tape
    4278 4286 weight3 65 = true := by decide +kernel

private theorem group4 : checkGroup (readF Row32.data) (readB data) tape
    4292 4296 weight4 79 = true := by decide +kernel

private theorem group5 : checkGroup (readF Row32.data) (readB data) tape
    4305 4312 weight5 93 = true := by decide +kernel

private theorem group6 : checkGroup (readF Row32.data) (readB data) tape
    4319 4326 weight6 107 = true := by decide +kernel

private theorem group7 : checkGroup (readF Row32.data) (readB data) tape
    4334 4339 weight7 121 = true := by decide +kernel

private theorem group8 : checkGroup (readF Row32.data) (readB data) tape
    4346 4353 weight8 135 = true := by decide +kernel

private theorem group9 : checkGroup (readF Row32.data) (readB data) tape
    4360 4366 weight9 149 = true := by decide +kernel

private theorem group10 : checkGroup (readF Row32.data) (readB data) tape
    4375 4380 weight10 163 = true := by decide +kernel

private theorem group11 : checkGroup (readF Row32.data) (readB data) tape
    4388 4393 weight11 177 = true := by decide +kernel

private theorem group12 : checkGroup (readF Row32.data) (readB data) tape
    4401 4407 weight12 191 = true := by decide +kernel

private theorem group13 : checkGroup (readF Row32.data) (readB data) tape
    4419 4426 weight13 205 = true := by decide +kernel

private theorem group14 : checkGroup (readF Row32.data) (readB data) tape
    4433 4441 weight14 219 = true := by decide +kernel

private theorem group15 : checkGroup (readF Row32.data) (readB data) tape
    4447 4455 weight15 233 = true := by decide +kernel

private theorem group16 : checkGroup (readF Row32.data) (readB data) tape
    4461 4466 weight16 247 = true := by decide +kernel

private theorem group17 : checkGroup (readF Row32.data) (readB data) tape
    4474 4481 weight17 261 = true := by decide +kernel

private theorem group18 : checkGroup (readF Row32.data) (readB data) tape
    4488 4495 weight18 275 = true := by decide +kernel

private theorem group19 : checkGroup (readF Row32.data) (readB data) tape
    4501 4508 weight19 289 = true := by decide +kernel

private theorem group20 : checkGroup (readF Row32.data) (readB data) tape
    4515 4521 weight20 303 = true := by decide +kernel

private theorem group21 : checkGroup (readF Row32.data) (readB data) tape
    4528 4535 weight21 317 = true := by decide +kernel

private theorem group22 : checkGroup (readF Row32.data) (readB data) tape
    4544 4548 weight22 331 = true := by decide +kernel

private theorem group23 : checkGroup (readF Row32.data) (readB data) tape
    4556 4562 weight23 345 = true := by decide +kernel

private theorem group24 : checkGroup (readF Row32.data) (readB data) tape
    4570 4576 weight24 359 = true := by decide +kernel

private theorem group25 : checkGroup (readF Row32.data) (readB data) tape
    4585 4590 weight25 373 = true := by decide +kernel

private theorem group26 : checkGroup (readF Row32.data) (readB data) tape
    4600 4610 weight26 387 = true := by decide +kernel

private theorem group27 : checkGroup (readF Row32.data) (readB data) tape
    4615 4620 weight27 401 = true := by decide +kernel

private theorem group28 : checkGroup (readF Row32.data) (readB data) tape
    4629 4636 weight28 415 = true := by decide +kernel

private theorem group29 : checkGroup (readF Row32.data) (readB data) tape
    4643 4650 weight29 429 = true := by decide +kernel

private theorem group30 : checkGroup (readF Row32.data) (readB data) tape
    4656 4663 weight30 443 = true := by decide +kernel

private theorem group31 : checkGroup (readF Row32.data) (readB data) tape
    4670 4676 weight31 457 = true := by decide +kernel

private theorem group32 : checkGroup (readF Row32.data) (readB data) tape
    4683 4690 weight32 471 = true := by decide +kernel

private theorem group33 : checkGroup (readF Row32.data) (readB data) tape
    4697 4704 weight33 485 = true := by decide +kernel

private theorem group34 : checkGroup (readF Row32.data) (readB data) tape
    4710 4717 weight34 499 = true := by decide +kernel

private theorem group35 : checkGroup (readF Row32.data) (readB data) tape
    4724 4731 weight35 513 = true := by decide +kernel

private theorem group36 : checkGroup (readF Row32.data) (readB data) tape
    4738 4744 weight36 527 = true := by decide +kernel

private theorem group37 : checkGroup (readF Row32.data) (readB data) tape
    4753 4758 weight37 541 = true := by decide +kernel

private theorem group38 : checkGroup (readF Row32.data) (readB data) tape
    4765 4773 weight38 555 = true := by decide +kernel

private theorem group39 : checkGroup (readF Row32.data) (readB data) tape
    4781 4788 weight39 569 = true := by decide +kernel

private theorem group40 : checkGroup (readF Row32.data) (readB data) tape
    4797 4803 weight40 583 = true := by decide +kernel

private theorem group41 : checkGroup (readF Row32.data) (readB data) tape
    4811 4817 weight41 597 = true := by decide +kernel

private theorem group42 : checkGroup (readF Row32.data) (readB data) tape
    4824 4831 weight42 611 = true := by decide +kernel

private theorem group43 : checkGroup (readF Row32.data) (readB data) tape
    4838 4845 weight43 625 = true := by decide +kernel

private theorem group44 : checkGroup (readF Row32.data) (readB data) tape
    4852 4859 weight44 639 = true := by decide +kernel

private theorem group45 : checkGroup (readF Row32.data) (readB data) tape
    4865 4872 weight45 653 = true := by decide +kernel

private theorem group46 : checkGroup (readF Row32.data) (readB data) tape
    4879 4886 weight46 667 = true := by decide +kernel

private theorem group47 : checkGroup (readF Row32.data) (readB data) tape
    4892 4899 weight47 681 = true := by decide +kernel

private theorem group48 : checkGroup (readF Row32.data) (readB data) tape
    4906 4913 weight48 695 = true := by decide +kernel

private theorem group49 : checkGroup (readF Row32.data) (readB data) tape
    4920 4926 weight49 709 = true := by decide +kernel

private theorem group50 : checkGroup (readF Row32.data) (readB data) tape
    4934 4940 weight50 723 = true := by decide +kernel

private theorem group51 : checkGroup (readF Row32.data) (readB data) tape
    4948 4956 weight51 737 = true := by decide +kernel

private theorem group52 : checkGroup (readF Row32.data) (readB data) tape
    4963 4971 weight52 751 = true := by decide +kernel

private theorem group53 : checkGroup (readF Row32.data) (readB data) tape
    4979 4985 weight53 765 = true := by decide +kernel

private theorem group54 : checkGroup (readF Row32.data) (readB data) tape
    4991 4999 weight54 779 = true := by decide +kernel

private def base := ordinary Row32.data data flag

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
    (hp : Verified Row32.data) : Verified data := by
  apply step_verified (flag := flag) hq hp top_ok all_rows
  intro ha
  unfold flag
  exact (MarkedOK.join (MarkedOK.join (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group0) (MarkedOK.join (mark_ok hq hp.2 ha rates group1) (mark_ok hq hp.2 ha rates group2))) (MarkedOK.join (mark_ok hq hp.2 ha rates group3) (MarkedOK.join (mark_ok hq hp.2 ha rates group4) (mark_ok hq hp.2 ha rates group5)))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group6) (MarkedOK.join (mark_ok hq hp.2 ha rates group7) (mark_ok hq hp.2 ha rates group8))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group9) (mark_ok hq hp.2 ha rates group10)) (MarkedOK.join (mark_ok hq hp.2 ha rates group11) (mark_ok hq hp.2 ha rates group12))))) (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group13) (MarkedOK.join (mark_ok hq hp.2 ha rates group14) (mark_ok hq hp.2 ha rates group15))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group16) (mark_ok hq hp.2 ha rates group17)) (MarkedOK.join (mark_ok hq hp.2 ha rates group18) (mark_ok hq hp.2 ha rates group19)))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group20) (MarkedOK.join (mark_ok hq hp.2 ha rates group21) (mark_ok hq hp.2 ha rates group22))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group23) (mark_ok hq hp.2 ha rates group24)) (MarkedOK.join (mark_ok hq hp.2 ha rates group25) (mark_ok hq hp.2 ha rates group26)))))) (MarkedOK.join (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group27) (MarkedOK.join (mark_ok hq hp.2 ha rates group28) (mark_ok hq hp.2 ha rates group29))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group30) (mark_ok hq hp.2 ha rates group31)) (MarkedOK.join (mark_ok hq hp.2 ha rates group32) (mark_ok hq hp.2 ha rates group33)))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group34) (MarkedOK.join (mark_ok hq hp.2 ha rates group35) (mark_ok hq hp.2 ha rates group36))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group37) (mark_ok hq hp.2 ha rates group38)) (MarkedOK.join (mark_ok hq hp.2 ha rates group39) (mark_ok hq hp.2 ha rates group40))))) (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group41) (MarkedOK.join (mark_ok hq hp.2 ha rates group42) (mark_ok hq hp.2 ha rates group43))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group44) (mark_ok hq hp.2 ha rates group45)) (MarkedOK.join (mark_ok hq hp.2 ha rates group46) (mark_ok hq hp.2 ha rates group47)))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group48) (MarkedOK.join (mark_ok hq hp.2 ha rates group49) (mark_ok hq hp.2 ha rates group50))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group51) (mark_ok hq hp.2 ha rates group52)) (MarkedOK.join (mark_ok hq hp.2 ha rates group53) (mark_ok hq hp.2 ha rates group54)))))))

end TwoSieve.Grid.Row33
