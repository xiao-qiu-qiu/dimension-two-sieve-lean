import GridRound
import Row29Data
import Row28Data

namespace TwoSieve.Grid.Row29
open Rows Packed MeasureTheory

set_option maxHeartbeats 200000000
set_option maxRecDepth 50000

private def flag := (unionMark (unionMark (unionMark (unionMark (unionMark (unionMark (mark 4235 4239) (mark 4246 4255)) (unionMark (mark 4260 4272) (mark 4272 4283))) (unionMark (unionMark (mark 4285 4293) (mark 4299 4310)) (unionMark (mark 4312 4324) (unionMark (mark 4324 4332) (mark 4338 4349))))) (unionMark (unionMark (unionMark (mark 4352 4361) (mark 4363 4371)) (unionMark (mark 4377 4387) (mark 4391 4402))) (unionMark (unionMark (mark 4402 4410) (mark 4416 4426)) (unionMark (mark 4430 4441) (unionMark (mark 4441 4449) (mark 4454 4464)))))) (unionMark (unionMark (unionMark (unionMark (mark 4469 4479) (mark 4480 4488)) (unionMark (mark 4493 4503) (mark 4508 4519))) (unionMark (unionMark (mark 4519 4529) (mark 4532 4541)) (unionMark (mark 4547 4558) (unionMark (mark 4558 4571) (mark 4571 4580))))) (unionMark (unionMark (unionMark (mark 4585 4596) (mark 4599 4610)) (unionMark (mark 4610 4618) (unionMark (mark 4624 4634) (mark 4638 4649)))) (unionMark (unionMark (mark 4649 4657) (mark 4663 4673)) (unionMark (mark 4677 4688) (unionMark (mark 4688 4696) (mark 4701 4711))))))) (unionMark (unionMark (unionMark (unionMark (unionMark (mark 4716 4727) (mark 4727 4736)) (unionMark (mark 4740 4750) (mark 4755 4766))) (unionMark (unionMark (mark 4766 4777) (mark 4779 4788)) (unionMark (mark 4793 4802) (unionMark (mark 4807 4816) (mark 4820 4829))))) (unionMark (unionMark (unionMark (mark 4833 4843) (mark 4846 4857)) (unionMark (mark 4858 4870) (unionMark (mark 4870 4883) (mark 4883 4893)))) (unionMark (unionMark (mark 4896 4905) (mark 4909 4917)) (unionMark (mark 4922 4931) (unionMark (mark 4936 4944) (mark 4949 4957)))))) (unionMark (unionMark (unionMark (unionMark (mark 4962 4971) (mark 4976 4984)) (unionMark (mark 4989 4998) (mark 5002 5011))) (unionMark (unionMark (mark 5015 5025) (mark 5028 5039)) (unionMark (mark 5039 5052) (unionMark (mark 5052 5065) (mark 5065 5076))))) (unionMark (unionMark (unionMark (mark 5078 5087) (mark 5091 5103)) (unionMark (mark 5105 5117) (unionMark (mark 5117 5130) (mark 5130 5140)))) (unionMark (unionMark (mark 5144 5154) (mark 5157 5169)) (unionMark (mark 5169 5182) (unionMark (mark 5182 5192) (mark 5195 5200))))))))

private theorem rates : checkRates (readF Row28.data) tape = true := by
  decide +kernel

private theorem group0 : checkGroup (readF Row28.data) (readB data) tape
    4235 4239 weight0 23 = true := by decide +kernel

private theorem group1 : checkGroup (readF Row28.data) (readB data) tape
    4246 4255 weight1 36 = true := by decide +kernel

private theorem group2 : checkGroup (readF Row28.data) (readB data) tape
    4260 4272 weight2 49 = true := by decide +kernel

private theorem group3 : checkGroup (readF Row28.data) (readB data) tape
    4272 4283 weight3 62 = true := by decide +kernel

private theorem group4 : checkGroup (readF Row28.data) (readB data) tape
    4285 4293 weight4 75 = true := by decide +kernel

private theorem group5 : checkGroup (readF Row28.data) (readB data) tape
    4299 4310 weight5 88 = true := by decide +kernel

private theorem group6 : checkGroup (readF Row28.data) (readB data) tape
    4312 4324 weight6 101 = true := by decide +kernel

private theorem group7 : checkGroup (readF Row28.data) (readB data) tape
    4324 4332 weight7 114 = true := by decide +kernel

private theorem group8 : checkGroup (readF Row28.data) (readB data) tape
    4338 4349 weight8 127 = true := by decide +kernel

private theorem group9 : checkGroup (readF Row28.data) (readB data) tape
    4352 4361 weight9 140 = true := by decide +kernel

private theorem group10 : checkGroup (readF Row28.data) (readB data) tape
    4363 4371 weight10 153 = true := by decide +kernel

private theorem group11 : checkGroup (readF Row28.data) (readB data) tape
    4377 4387 weight11 166 = true := by decide +kernel

private theorem group12 : checkGroup (readF Row28.data) (readB data) tape
    4391 4402 weight12 179 = true := by decide +kernel

private theorem group13 : checkGroup (readF Row28.data) (readB data) tape
    4402 4410 weight13 192 = true := by decide +kernel

private theorem group14 : checkGroup (readF Row28.data) (readB data) tape
    4416 4426 weight14 205 = true := by decide +kernel

private theorem group15 : checkGroup (readF Row28.data) (readB data) tape
    4430 4441 weight15 218 = true := by decide +kernel

private theorem group16 : checkGroup (readF Row28.data) (readB data) tape
    4441 4449 weight16 231 = true := by decide +kernel

private theorem group17 : checkGroup (readF Row28.data) (readB data) tape
    4454 4464 weight17 244 = true := by decide +kernel

private theorem group18 : checkGroup (readF Row28.data) (readB data) tape
    4469 4479 weight18 257 = true := by decide +kernel

private theorem group19 : checkGroup (readF Row28.data) (readB data) tape
    4480 4488 weight19 270 = true := by decide +kernel

private theorem group20 : checkGroup (readF Row28.data) (readB data) tape
    4493 4503 weight20 283 = true := by decide +kernel

private theorem group21 : checkGroup (readF Row28.data) (readB data) tape
    4508 4519 weight21 296 = true := by decide +kernel

private theorem group22 : checkGroup (readF Row28.data) (readB data) tape
    4519 4529 weight22 309 = true := by decide +kernel

private theorem group23 : checkGroup (readF Row28.data) (readB data) tape
    4532 4541 weight23 322 = true := by decide +kernel

private theorem group24 : checkGroup (readF Row28.data) (readB data) tape
    4547 4558 weight24 335 = true := by decide +kernel

private theorem group25 : checkGroup (readF Row28.data) (readB data) tape
    4558 4571 weight25 348 = true := by decide +kernel

private theorem group26 : checkGroup (readF Row28.data) (readB data) tape
    4571 4580 weight26 361 = true := by decide +kernel

private theorem group27 : checkGroup (readF Row28.data) (readB data) tape
    4585 4596 weight27 374 = true := by decide +kernel

private theorem group28 : checkGroup (readF Row28.data) (readB data) tape
    4599 4610 weight28 387 = true := by decide +kernel

private theorem group29 : checkGroup (readF Row28.data) (readB data) tape
    4610 4618 weight29 400 = true := by decide +kernel

private theorem group30 : checkGroup (readF Row28.data) (readB data) tape
    4624 4634 weight30 413 = true := by decide +kernel

private theorem group31 : checkGroup (readF Row28.data) (readB data) tape
    4638 4649 weight31 426 = true := by decide +kernel

private theorem group32 : checkGroup (readF Row28.data) (readB data) tape
    4649 4657 weight32 439 = true := by decide +kernel

private theorem group33 : checkGroup (readF Row28.data) (readB data) tape
    4663 4673 weight33 452 = true := by decide +kernel

private theorem group34 : checkGroup (readF Row28.data) (readB data) tape
    4677 4688 weight34 465 = true := by decide +kernel

private theorem group35 : checkGroup (readF Row28.data) (readB data) tape
    4688 4696 weight35 478 = true := by decide +kernel

private theorem group36 : checkGroup (readF Row28.data) (readB data) tape
    4701 4711 weight36 491 = true := by decide +kernel

private theorem group37 : checkGroup (readF Row28.data) (readB data) tape
    4716 4727 weight37 504 = true := by decide +kernel

private theorem group38 : checkGroup (readF Row28.data) (readB data) tape
    4727 4736 weight38 517 = true := by decide +kernel

private theorem group39 : checkGroup (readF Row28.data) (readB data) tape
    4740 4750 weight39 530 = true := by decide +kernel

private theorem group40 : checkGroup (readF Row28.data) (readB data) tape
    4755 4766 weight40 543 = true := by decide +kernel

private theorem group41 : checkGroup (readF Row28.data) (readB data) tape
    4766 4777 weight41 556 = true := by decide +kernel

private theorem group42 : checkGroup (readF Row28.data) (readB data) tape
    4779 4788 weight42 569 = true := by decide +kernel

private theorem group43 : checkGroup (readF Row28.data) (readB data) tape
    4793 4802 weight43 582 = true := by decide +kernel

private theorem group44 : checkGroup (readF Row28.data) (readB data) tape
    4807 4816 weight44 595 = true := by decide +kernel

private theorem group45 : checkGroup (readF Row28.data) (readB data) tape
    4820 4829 weight45 608 = true := by decide +kernel

private theorem group46 : checkGroup (readF Row28.data) (readB data) tape
    4833 4843 weight46 621 = true := by decide +kernel

private theorem group47 : checkGroup (readF Row28.data) (readB data) tape
    4846 4857 weight47 634 = true := by decide +kernel

private theorem group48 : checkGroup (readF Row28.data) (readB data) tape
    4858 4870 weight48 647 = true := by decide +kernel

private theorem group49 : checkGroup (readF Row28.data) (readB data) tape
    4870 4883 weight49 660 = true := by decide +kernel

private theorem group50 : checkGroup (readF Row28.data) (readB data) tape
    4883 4893 weight50 673 = true := by decide +kernel

private theorem group51 : checkGroup (readF Row28.data) (readB data) tape
    4896 4905 weight51 686 = true := by decide +kernel

private theorem group52 : checkGroup (readF Row28.data) (readB data) tape
    4909 4917 weight52 699 = true := by decide +kernel

private theorem group53 : checkGroup (readF Row28.data) (readB data) tape
    4922 4931 weight53 712 = true := by decide +kernel

private theorem group54 : checkGroup (readF Row28.data) (readB data) tape
    4936 4944 weight54 725 = true := by decide +kernel

private theorem group55 : checkGroup (readF Row28.data) (readB data) tape
    4949 4957 weight55 738 = true := by decide +kernel

private theorem group56 : checkGroup (readF Row28.data) (readB data) tape
    4962 4971 weight56 751 = true := by decide +kernel

private theorem group57 : checkGroup (readF Row28.data) (readB data) tape
    4976 4984 weight57 764 = true := by decide +kernel

private theorem group58 : checkGroup (readF Row28.data) (readB data) tape
    4989 4998 weight58 777 = true := by decide +kernel

private theorem group59 : checkGroup (readF Row28.data) (readB data) tape
    5002 5011 weight59 790 = true := by decide +kernel

private theorem group60 : checkGroup (readF Row28.data) (readB data) tape
    5015 5025 weight60 803 = true := by decide +kernel

private theorem group61 : checkGroup (readF Row28.data) (readB data) tape
    5028 5039 weight61 816 = true := by decide +kernel

private theorem group62 : checkGroup (readF Row28.data) (readB data) tape
    5039 5052 weight62 829 = true := by decide +kernel

private theorem group63 : checkGroup (readF Row28.data) (readB data) tape
    5052 5065 weight63 842 = true := by decide +kernel

private theorem group64 : checkGroup (readF Row28.data) (readB data) tape
    5065 5076 weight64 855 = true := by decide +kernel

private theorem group65 : checkGroup (readF Row28.data) (readB data) tape
    5078 5087 weight65 868 = true := by decide +kernel

private theorem group66 : checkGroup (readF Row28.data) (readB data) tape
    5091 5103 weight66 881 = true := by decide +kernel

private theorem group67 : checkGroup (readF Row28.data) (readB data) tape
    5105 5117 weight67 894 = true := by decide +kernel

private theorem group68 : checkGroup (readF Row28.data) (readB data) tape
    5117 5130 weight68 907 = true := by decide +kernel

private theorem group69 : checkGroup (readF Row28.data) (readB data) tape
    5130 5140 weight69 920 = true := by decide +kernel

private theorem group70 : checkGroup (readF Row28.data) (readB data) tape
    5144 5154 weight70 933 = true := by decide +kernel

private theorem group71 : checkGroup (readF Row28.data) (readB data) tape
    5157 5169 weight71 946 = true := by decide +kernel

private theorem group72 : checkGroup (readF Row28.data) (readB data) tape
    5169 5182 weight72 959 = true := by decide +kernel

private theorem group73 : checkGroup (readF Row28.data) (readB data) tape
    5182 5192 weight73 972 = true := by decide +kernel

private theorem group74 : checkGroup (readF Row28.data) (readB data) tape
    5195 5200 weight74 985 = true := by decide +kernel

private def base := ordinary Row28.data data flag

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
    (hp : Verified Row28.data) : Verified data := by
  apply step_verified (flag := flag) hq hp top_ok all_rows
  intro ha
  unfold flag
  exact (MarkedOK.join (MarkedOK.join (MarkedOK.join (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group0) (mark_ok hq hp.2 ha rates group1)) (MarkedOK.join (mark_ok hq hp.2 ha rates group2) (mark_ok hq hp.2 ha rates group3))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group4) (mark_ok hq hp.2 ha rates group5)) (MarkedOK.join (mark_ok hq hp.2 ha rates group6) (MarkedOK.join (mark_ok hq hp.2 ha rates group7) (mark_ok hq hp.2 ha rates group8))))) (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group9) (mark_ok hq hp.2 ha rates group10)) (MarkedOK.join (mark_ok hq hp.2 ha rates group11) (mark_ok hq hp.2 ha rates group12))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group13) (mark_ok hq hp.2 ha rates group14)) (MarkedOK.join (mark_ok hq hp.2 ha rates group15) (MarkedOK.join (mark_ok hq hp.2 ha rates group16) (mark_ok hq hp.2 ha rates group17)))))) (MarkedOK.join (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group18) (mark_ok hq hp.2 ha rates group19)) (MarkedOK.join (mark_ok hq hp.2 ha rates group20) (mark_ok hq hp.2 ha rates group21))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group22) (mark_ok hq hp.2 ha rates group23)) (MarkedOK.join (mark_ok hq hp.2 ha rates group24) (MarkedOK.join (mark_ok hq hp.2 ha rates group25) (mark_ok hq hp.2 ha rates group26))))) (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group27) (mark_ok hq hp.2 ha rates group28)) (MarkedOK.join (mark_ok hq hp.2 ha rates group29) (MarkedOK.join (mark_ok hq hp.2 ha rates group30) (mark_ok hq hp.2 ha rates group31)))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group32) (mark_ok hq hp.2 ha rates group33)) (MarkedOK.join (mark_ok hq hp.2 ha rates group34) (MarkedOK.join (mark_ok hq hp.2 ha rates group35) (mark_ok hq hp.2 ha rates group36))))))) (MarkedOK.join (MarkedOK.join (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group37) (mark_ok hq hp.2 ha rates group38)) (MarkedOK.join (mark_ok hq hp.2 ha rates group39) (mark_ok hq hp.2 ha rates group40))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group41) (mark_ok hq hp.2 ha rates group42)) (MarkedOK.join (mark_ok hq hp.2 ha rates group43) (MarkedOK.join (mark_ok hq hp.2 ha rates group44) (mark_ok hq hp.2 ha rates group45))))) (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group46) (mark_ok hq hp.2 ha rates group47)) (MarkedOK.join (mark_ok hq hp.2 ha rates group48) (MarkedOK.join (mark_ok hq hp.2 ha rates group49) (mark_ok hq hp.2 ha rates group50)))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group51) (mark_ok hq hp.2 ha rates group52)) (MarkedOK.join (mark_ok hq hp.2 ha rates group53) (MarkedOK.join (mark_ok hq hp.2 ha rates group54) (mark_ok hq hp.2 ha rates group55)))))) (MarkedOK.join (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group56) (mark_ok hq hp.2 ha rates group57)) (MarkedOK.join (mark_ok hq hp.2 ha rates group58) (mark_ok hq hp.2 ha rates group59))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group60) (mark_ok hq hp.2 ha rates group61)) (MarkedOK.join (mark_ok hq hp.2 ha rates group62) (MarkedOK.join (mark_ok hq hp.2 ha rates group63) (mark_ok hq hp.2 ha rates group64))))) (MarkedOK.join (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group65) (mark_ok hq hp.2 ha rates group66)) (MarkedOK.join (mark_ok hq hp.2 ha rates group67) (MarkedOK.join (mark_ok hq hp.2 ha rates group68) (mark_ok hq hp.2 ha rates group69)))) (MarkedOK.join (MarkedOK.join (mark_ok hq hp.2 ha rates group70) (mark_ok hq hp.2 ha rates group71)) (MarkedOK.join (mark_ok hq hp.2 ha rates group72) (MarkedOK.join (mark_ok hq hp.2 ha rates group73) (mark_ok hq hp.2 ha rates group74))))))))

end TwoSieve.Grid.Row29
