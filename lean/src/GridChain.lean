import Row00Proof
import Row01Proof
import Row02Proof
import Row03Proof
import Row04Proof
import Row05Proof
import Row06Proof
import Row07Proof
import Row08Proof
import Row09Proof
import Row10Proof
import Row11Proof
import Row12Proof
import Row13Proof
import Row14Proof
import Row15Proof
import Row16Proof
import Row17Proof
import Row18Proof
import Row19Proof
import Row20Proof
import Row21Proof
import Row22Proof
import Row23Proof
import Row24Proof
import Row25Proof
import Row26Proof
import Row27Proof
import Row28Proof
import Row29Proof
import Row30Proof
import Row31Proof
import Row32Proof
import Row33Proof

namespace TwoSieve.Grid
open MeasureTheory Rows

theorem table_bound {μ : Measure ℝ} (h : QBounds μ) :
    1/50000 ≤ lower (421/100) := by
  have step0 := Row00.checked h
  have step1 := Row01.checked h step0
  have step2 := Row02.checked h step1
  have step3 := Row03.checked h step2
  have step4 := Row04.checked h step3
  have step5 := Row05.checked h step4
  have step6 := Row06.checked h step5
  have step7 := Row07.checked h step6
  have step8 := Row08.checked h step7
  have step9 := Row09.checked h step8
  have step10 := Row10.checked h step9
  have step11 := Row11.checked h step10
  have step12 := Row12.checked h step11
  have step13 := Row13.checked h step12
  have step14 := Row14.checked h step13
  have step15 := Row15.checked h step14
  have step16 := Row16.checked h step15
  have step17 := Row17.checked h step16
  have step18 := Row18.checked h step17
  have step19 := Row19.checked h step18
  have step20 := Row20.checked h step19
  have step21 := Row21.checked h step20
  have step22 := Row22.checked h step21
  have step23 := Row23.checked h step22
  have step24 := Row24.checked h step23
  have step25 := Row25.checked h step24
  have step26 := Row26.checked h step25
  have step27 := Row27.checked h step26
  have step28 := Row28.checked h step27
  have step29 := Row29.checked h step28
  have step30 := Row30.checked h step29
  have step31 := Row31.checked h step30
  have step32 := Row32.checked h step31
  have step33 := Row33.checked h step32
  have last : readF Row33.data 4210 = 20062851 := by decide +kernel
  exact endpoint step33 last (by decide)

end TwoSieve.Grid
