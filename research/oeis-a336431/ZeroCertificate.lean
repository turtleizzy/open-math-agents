import AnnularCover

namespace A336431

/-- The binary partitions are in the normalized signed index and in the normalized
integer to represent. Each leaf gives the practical modulus and a translation by
twice that modulus. The integer inequalities at every leaf are kernel checked. -/
private def zeroCertificate : AnnularTree :=
  (.xsplit 4875
    (.xsplit 2175
      (.xsplit 675
        (.xsplit 140
          (.xsplit 112
            (.xsplit 93
              (.xsplit 75
                (.root 4800 0)
                (.ysplit 25975 (.root 80 (-1)) (.root 4800 0)))
              (.xsplit 97
                (.ysplit 24702 (.root 80 (-1)) (.root 4800 0))
                (.xsplit 102
                  (.ysplit 23195 (.root 80 (-1)) (.ysplit 44299 (.root 96 (-1)) (.root 4800 0)))
                  (.ysplit 20553 (.root 80 (-1)) (.ysplit 40057 (.root 96 (-1)) (.root 4800 0))))))
            (.xsplit 123
              (.xsplit 121
                (.ysplit 37170 (.root 100 (-1)) (.root 4800 0))
                (.ysplit 36404 (.root 100 (-1)) (.ysplit 77244 (.root 120 (-1)) (.root 4800 0))))
              (.xsplit 126
                (.ysplit 35274 (.root 100 (-1)) (.ysplit 75514 (.root 120 (-1)) (.root 4800 0)))
                (.xsplit 131
                  (.ysplit 33491 (.root 100 (-1)) (.ysplit 72731 (.root 120 (-1)) (.root 4800 0)))
                  (.ysplit 30860 (.root 96 (-1)) (.ysplit 68036 (.root 120 (-1)) (.root 4800 0)))))))
          (.xsplit 225
            (.xsplit 159
              (.xsplit 150
                (.ysplit 28524 (.root 96 (-1)) (.ysplit 63300 (.root 120 (-1)) (.root 4800 0)))
                (.ysplit 26851 (.root 96 (-1)) (.ysplit 59467 (.root 120 (-1)) (.root 150 (-1)))))
              (.xsplit 168
                (.ysplit 56038 (.root 120 (-1)) (.root 150 (-1)))
                (.xsplit 187
                  (.ysplit 50114 (.root 120 (-1)) (.root 150 (-1)))
                  (.ysplit 43683 (.root 120 (-1)) (.ysplit 69693 (.root 150 (-1)) (.root 160 (-1)))))))
            (.xsplit 450
              (.xsplit 262
                (.ysplit 59297 (.root 150 (-1)) (.ysplit 68747 (.root 160 (-1)) (.root 192 (-1))))
                (.xsplit 300
                  (.ysplit 61393 (.root 160 (-1)) (.root 200 (-1)))
                  (.root 192 (-1))))
              (.xsplit 525
                (.root 240 (-1))
                (.xsplit 600
                  (.root 300 (-1))
                  (.root 300 (-1)))))))
        (.xsplit 1425
          (.xsplit 1050
            (.xsplit 825
              (.xsplit 750
                (.ysplit 43132 (.root 120 (-3)) (.root 400 (-1)))
                (.root 400 (-1)))
              (.xsplit 900
                (.ysplit 55687 (.root 150 (-3)) (.root 480 (-1)))
                (.xsplit 975
                  (.root 480 (-1))
                  (.ysplit 21625 (.root 100 (-5)) (.root 480 (-1))))))
            (.xsplit 1125
              (.xsplit 1087
                (.ysplit 27819 (.root 100 (-5)) (.root 192 (-3)))
                (.root 192 (-3)))
              (.xsplit 1200
                (.root 600 (-1))
                (.xsplit 1350
                  (.root 320 (-2))
                  (.ysplit 24160 (.root 96 (-7)) (.root 240 (-3)))))))
          (.xsplit 1800
            (.xsplit 1575
              (.xsplit 1500
                (.root 240 (-3))
                (.root 192 (-4)))
              (.xsplit 1650
                (.root 800 (-1))
                (.xsplit 1725
                  (.ysplit 43132 (.root 120 (-7)) (.root 800 (-1)))
                  (.root 300 (-3)))))
            (.xsplit 2025
              (.xsplit 1875
                (.root 300 (-3))
                (.xsplit 1950
                  (.root 960 (-1))
                  (.root 200 (-5))))
              (.xsplit 2100
                (.ysplit 55687 (.root 150 (-7)) (.root 200 (-5)))
                (.xsplit 2137
                  (.ysplit 55744 (.root 150 (-7)) (.root 200 (-5)))
                  (.ysplit 59110 (.root 150 (-7)) (.ysplit 70888 (.root 160 (-7)) (.root 192 (-6))))))))))
      (.xsplit 3721
        (.xsplit 2925
          (.xsplit 2550
            (.xsplit 2325
              (.xsplit 2250
                (.ysplit 60382 (.root 160 (-7)) (.root 192 (-6)))
                (.root 192 (-6)))
              (.xsplit 2400
                (.root 1200 (-1))
                (.xsplit 2475
                  (.root 1200 (-1))
                  (.root 320 (-4)))))
            (.xsplit 2700
              (.xsplit 2625
                (.root 320 (-4))
                (.root 192 (-7)))
              (.xsplit 2775
                (.root 192 (-7))
                (.xsplit 2850
                  (.root 200 (-7))
                  (.root 480 (-3))))))
          (.xsplit 3375
            (.xsplit 3150
              (.xsplit 3000
                (.root 300 (-5))
                (.root 192 (-8)))
              (.xsplit 3225
                (.root 1600 (-1))
                (.xsplit 3300
                  (.ysplit 55687 (.root 150 (-11)) (.root 1600 (-1)))
                  (.root 240 (-7)))))
            (.xsplit 3675
              (.xsplit 3450
                (.root 192 (-9))
                (.xsplit 3600
                  (.ysplit 60360 (.root 160 (-11)) (.root 600 (-3)))
                  (.root 600 (-3))))
              (.xsplit 3693
                (.ysplit 25947 (.root 96 (-19)) (.root 600 (-3)))
                (.xsplit 3712
                  (.ysplit 29158 (.root 96 (-19)) (.ysplit 40899 (.root 100 (-19)) (.root 600 (-3))))
                  (.ysplit 37170 (.root 100 (-19)) (.root 600 (-3))))))))
        (.xsplit 4425
          (.xsplit 3975
            (.xsplit 3750
              (.xsplit 3731
                (.ysplit 37390 (.root 96 (-19)) (.root 960 (-2)))
                (.ysplit 27846 (.root 100 (-19)) (.ysplit 41261 (.root 96 (-19)) (.root 960 (-2)))))
              (.xsplit 3825
                (.ysplit 21625 (.root 100 (-19)) (.root 960 (-2)))
                (.xsplit 3900
                  (.root 960 (-2))
                  (.ysplit 55687 (.root 150 (-13)) (.root 960 (-2))))))
            (.xsplit 4200
              (.xsplit 4050
                (.root 400 (-5))
                (.xsplit 4125
                  (.ysplit 43132 (.root 120 (-17)) (.root 400 (-5)))
                  (.root 300 (-7))))
              (.xsplit 4275
                (.root 300 (-7))
                (.xsplit 4350
                  (.root 240 (-9))
                  (.root 200 (-11))))))
          (.xsplit 4696
            (.xsplit 4575
              (.xsplit 4500
                (.root 320 (-7))
                (.ysplit 55687 (.root 150 (-15)) (.root 320 (-7))))
              (.xsplit 4650
                (.root 192 (-12))
                (.xsplit 4687
                  (.root 192 (-12))
                  (.root 192 (-12)))))
            (.xsplit 4706
              (.xsplit 4701
                (.ysplit 22628 (.root 80 (-29)) (.root 192 (-12)))
                (.xsplit 4703
                  (.ysplit 24088 (.root 80 (-29)) (.root 192 (-12)))
                  (.ysplit 24703 (.root 80 (-29)) (.root 2400 (-1)))))
              (.xsplit 4725
                (.ysplit 25642 (.root 80 (-29)) (.root 2400 (-1)))
                (.xsplit 4800
                  (.root 2400 (-1))
                  (.root 2400 (-1)))))))))
    (.xsplit 7462
      (.xsplit 5882
        (.xsplit 5325
          (.xsplit 4950
            (.xsplit 4897
              (.xsplit 4893
                (.ysplit 25975 (.root 80 (-31)) (.root 2400 (-1)))
                (.ysplit 24702 (.root 80 (-31)) (.root 2400 (-1))))
              (.xsplit 4902
                (.ysplit 23195 (.root 80 (-31)) (.root 192 (-13)))
                (.xsplit 4912
                  (.ysplit 20553 (.root 80 (-31)) (.root 192 (-13)))
                  (.root 192 (-13)))))
            (.xsplit 5100
              (.xsplit 5025
                (.root 192 (-13))
                (.ysplit 55687 (.root 150 (-17)) (.root 320 (-8))))
              (.xsplit 5175
                (.root 320 (-8))
                (.xsplit 5250
                  (.root 200 (-13))
                  (.root 240 (-11))))))
          (.xsplit 5700
            (.xsplit 5475
              (.xsplit 5400
                (.root 300 (-9))
                (.root 300 (-9)))
              (.xsplit 5550
                (.ysplit 43132 (.root 120 (-23)) (.root 400 (-7)))
                (.xsplit 5625
                  (.root 400 (-7))
                  (.ysplit 55687 (.root 150 (-19)) (.root 960 (-3))))))
            (.xsplit 5868
              (.xsplit 5775
                (.root 960 (-3))
                (.xsplit 5850
                  (.ysplit 21625 (.root 100 (-29)) (.root 960 (-3)))
                  (.ysplit 27848 (.root 100 (-29)) (.ysplit 41679 (.root 96 (-31)) (.root 960 (-3))))))
              (.xsplit 5877
                (.ysplit 38128 (.root 96 (-31)) (.root 960 (-3)))
                (.xsplit 5879
                  (.ysplit 37402 (.root 96 (-31)) (.root 960 (-3)))
                  (.ysplit 37179 (.root 100 (-29)) (.root 600 (-5))))))))
        (.xsplit 6675
          (.xsplit 6150
            (.xsplit 5906
              (.xsplit 5887
                (.ysplit 38379 (.root 100 (-29)) (.root 600 (-5)))
                (.ysplit 29384 (.root 96 (-31)) (.ysplit 40463 (.root 100 (-29)) (.root 600 (-5)))))
              (.xsplit 5925
                (.ysplit 25945 (.root 96 (-31)) (.root 600 (-5)))
                (.xsplit 6000
                  (.root 600 (-5))
                  (.ysplit 60360 (.root 160 (-19)) (.root 600 (-5))))))
            (.xsplit 6375
              (.xsplit 6225
                (.root 192 (-16))
                (.xsplit 6300
                  (.root 240 (-13))
                  (.ysplit 55687 (.root 150 (-21)) (.root 1600 (-2)))))
              (.xsplit 6450
                (.root 1600 (-2))
                (.xsplit 6600
                  (.root 192 (-17))
                  (.root 300 (-11))))))
          (.xsplit 7050
            (.xsplit 6825
              (.xsplit 6750
                (.root 480 (-7))
                (.root 200 (-17)))
              (.xsplit 6900
                (.root 192 (-18))
                (.xsplit 6975
                  (.root 192 (-18))
                  (.root 320 (-11)))))
            (.xsplit 7275
              (.xsplit 7125
                (.root 320 (-11))
                (.xsplit 7200
                  (.root 1200 (-3))
                  (.root 1200 (-3))))
              (.xsplit 7350
                (.root 192 (-19))
                (.xsplit 7425
                  (.ysplit 60382 (.root 160 (-23)) (.root 192 (-19)))
                  (.ysplit 59297 (.root 150 (-25)) (.ysplit 70889 (.root 160 (-23)) (.root 192 (-19))))))))))
      (.xsplit 9000
        (.xsplit 8175
          (.xsplit 7800
            (.xsplit 7575
              (.xsplit 7500
                (.ysplit 55743 (.root 150 (-25)) (.root 200 (-19)))
                (.ysplit 55687 (.root 150 (-25)) (.root 200 (-19))))
              (.xsplit 7650
                (.root 200 (-19))
                (.xsplit 7725
                  (.root 960 (-4))
                  (.root 300 (-13)))))
            (.xsplit 7950
              (.xsplit 7875
                (.root 300 (-13))
                (.ysplit 43132 (.root 120 (-33)) (.root 800 (-5))))
              (.xsplit 8025
                (.root 800 (-5))
                (.xsplit 8100
                  (.root 192 (-21))
                  (.root 240 (-17))))))
          (.xsplit 8550
            (.xsplit 8400
              (.xsplit 8250
                (.ysplit 24160 (.root 96 (-43)) (.root 240 (-17)))
                (.root 320 (-13)))
              (.xsplit 8475
                (.root 600 (-7))
                (.xsplit 8512
                  (.root 192 (-22))
                  (.ysplit 27818 (.root 100 (-43)) (.root 192 (-22))))))
            (.xsplit 8775
              (.xsplit 8625
                (.ysplit 21625 (.root 100 (-43)) (.root 480 (-9)))
                (.xsplit 8700
                  (.root 480 (-9))
                  (.ysplit 55687 (.root 150 (-29)) (.root 480 (-9)))))
              (.xsplit 8850
                (.root 400 (-11))
                (.xsplit 8925
                  (.ysplit 43132 (.root 120 (-37)) (.root 400 (-11)))
                  (.root 300 (-15)))))))
        (.xsplit 9468
          (.xsplit 9375
            (.xsplit 9150
              (.xsplit 9075
                (.root 300 (-15))
                (.root 240 (-19)))
              (.xsplit 9300
                (.root 192 (-24))
                (.xsplit 9337
                  (.ysplit 61394 (.root 160 (-29)) (.root 200 (-23)))
                  (.ysplit 59110 (.root 150 (-31)) (.ysplit 68460 (.root 160 (-29)) (.root 192 (-24)))))))
            (.xsplit 9440
              (.xsplit 9412
                (.ysplit 43684 (.root 120 (-39)) (.ysplit 69694 (.root 150 (-31)) (.root 160 (-29))))
                (.xsplit 9431
                  (.ysplit 49853 (.root 120 (-39)) (.root 150 (-31)))
                  (.ysplit 55682 (.root 120 (-39)) (.root 150 (-31)))))
              (.xsplit 9450
                (.ysplit 26689 (.root 96 (-49)) (.ysplit 59065 (.root 120 (-39)) (.root 150 (-31))))
                (.xsplit 9459
                  (.ysplit 28525 (.root 96 (-49)) (.ysplit 63301 (.root 120 (-39)) (.root 4800 (-1))))
                  (.ysplit 30604 (.root 96 (-49)) (.ysplit 67540 (.root 120 (-39)) (.root 4800 (-1))))))))
          (.xsplit 9487
            (.xsplit 9477
              (.xsplit 9472
                (.ysplit 33152 (.root 100 (-47)) (.ysplit 72192 (.root 120 (-39)) (.root 4800 (-1))))
                (.ysplit 34544 (.root 100 (-47)) (.ysplit 74384 (.root 120 (-39)) (.root 4800 (-1)))))
              (.xsplit 9479
                (.ysplit 36404 (.root 100 (-47)) (.ysplit 77244 (.root 120 (-39)) (.root 4800 (-1))))
                (.xsplit 9482
                  (.ysplit 37179 (.root 100 (-47)) (.root 4800 (-1)))
                  (.ysplit 38379 (.root 100 (-47)) (.root 4800 (-1))))))
            (.xsplit 9503
              (.xsplit 9496
                (.ysplit 39662 (.root 96 (-49)) (.root 4800 (-1)))
                (.xsplit 9501
                  (.ysplit 22628 (.root 80 (-59)) (.ysplit 43412 (.root 96 (-49)) (.root 4800 (-1))))
                  (.ysplit 24088 (.root 80 (-59)) (.ysplit 45672 (.root 96 (-49)) (.root 4800 (-1))))))
              (.xsplit 9506
                (.ysplit 24703 (.root 80 (-59)) (.root 4800 (-1)))
                (.xsplit 9525
                  (.ysplit 25642 (.root 80 (-59)) (.root 4800 (-1)))
                  (.root 4800 (-1))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem zeroCertificate_valid : zeroCertificate.check 0 9600 20000 80000 = true := by
  decide +kernel

theorem annular_cover_zero {u n D : ℤ} (hD : 1 ≤ D) (hu0 : 0 ≤ u) (hu1 : u ≤ 9600*D)
    (hn0 : 20000*D^2 ≤ n) (hn1 : n ≤ 80000*D^2) :
    ∃ m ∈ annularBases, ∃ z : ℤ, H (u+2*m*D*z) < n ∧
      n-H (u+2*m*D*z) ≤ m*(sigma m:ℤ)*D^2 :=
  zeroCertificate.sound _ _ _ _ zeroCertificate_valid hD (by simpa using hu0) hu1 hn0 hn1

end A336431
