module

public import CubicFiveCountsCore

namespace ThreeCubesResearch.CubicFiveCounts

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_1 : group6 1 = (6227,2615,150,120,107) := by
  rw [group6]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_2 : group6 2 = (15232,4297,300,240,218) := by
  rw [group6]
  rw [group6_1]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_3 : group6 3 = (2615,12248,411,348,347) := by
  rw [group6]
  rw [group6_2]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_4 : group6 4 = (662,12247,556,508,473) := by
  rw [group6]
  rw [group6_3]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_5 : group6 5 = (7942,9632,682,631,605) := by
  rw [group6]
  rw [group6_4]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_6 : group6 6 = (4297,9235,808,784,731) := by
  rw [group6]
  rw [group6_5]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_7 : group6 7 = (13938,12642,949,925,857) := by
  rw [group6]
  rw [group6_6]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_8 : group6 8 = (3636,4295,1090,1057,980) := by
  rw [group6]
  rw [group6_7]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_9 : group6 9 = (12248,10293,1228,1213,1127) := by
  rw [group6]
  rw [group6_8]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_10 : group6 10 = (14596,4933,1357,1351,1226) := by
  rw [group6]
  rw [group6_9]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_11 : group6 11 = (13275,7941,1492,1492,1367) := by
  rw [group6]
  rw [group6_10]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_12 : group6 12 = (12247,4296,1633,1627,1469) := by
  rw [group6]
  rw [group6_11]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_13 : group6 13 = (12249,9633,1762,1750,1601) := by
  rw [group6]
  rw [group6_12]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_14 : group6 14 = (1323,8575,1888,1837,1733) := by
  rw [group6]
  rw [group6_13]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_15 : group6 15 = (9632,664,2038,1975,1850) := by
  rw [group6]
  rw [group6_14]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_16 : group6 16 = (11587,12643,2194,2113,1970) := by
  rw [group6]
  rw [group6_15]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_17 : group6 17 = (9631,3635,2332,2257,2081) := by
  rw [group6]
  rw [group6_16]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_18 : group6 18 = (9235,13935,2446,2394,2231) := by
  rw [group6]
  rw [group6_17]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_19 : group6 19 = (13279,13276,2575,2511,2363) := by
  rw [group6]
  rw [group6_18]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_20 : group6 20 = (6645,663,2699,2652,2504) := by
  rw [group6]
  rw [group6_19]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_21 : group6 21 = (12642,13278,2819,2841,2637) := by
  rw [group6]
  rw [group6_20]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_22 : group6 22 = (1958,2618,2975,2952,2757) := by
  rw [group6]
  rw [group6_21]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_23 : group6 23 = (12245,5592,3107,3087,2874) := by
  rw [group6]
  rw [group6_22]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_24 : group6 24 = (4295,4934,3216,3228,3024) := by
  rw [group6]
  rw [group6_23]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_25 : group6 25 = (9239,7281,3372,3369,3156) := by
  rw [group6]
  rw [group6_24]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_26 : group6 26 = (10927,7943,3495,3541,3282) := by
  rw [group6]
  rw [group6_25]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_27 : group6 27 = (10293,6226,3651,3682,3399) := by
  rw [group6]
  rw [group6_26]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_28 : group6 28 = (13277,1322,3774,3838,3513) := by
  rw [group6]
  rw [group6_27]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_29 : group6 29 = (1321,10291,3888,3973,3657) := by
  rw [group6]
  rw [group6_28]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_30 : group6 30 = (4933,6228,4017,4114,3792) := by
  rw [group6]
  rw [group6_29]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_31 : group6 31 = (3,2,4146,4255,3939) := by
  rw [group6]
  rw [group6_30]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_32 : group6 32 = (10926,1955,4272,4399,4062) := by
  rw [group6]
  rw [group6_31]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_33 : group6 33 = (7941,7944,4416,4528,4194) := by
  rw [group6]
  rw [group6_32]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_34 : group6 34 = (1320,5591,4566,4657,4293) := by
  rw [group6]
  rw [group6_33]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_35 : group6 35 = (1956,5594,4702,4801,4419) := by
  rw [group6]
  rw [group6_34]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_36 : group6 36 = (4296,3639,4852,4984,4548) := by
  rw [group6]
  rw [group6_35]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_37 : group6 37 = (11586,14595,4987,5098,4686) := by
  rw [group6]
  rw [group6_36]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_38 : group6 38 = (7284,9634,5107,5221,4779) := by
  rw [group6]
  rw [group6_37]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_39 : group6 39 = (9633,7940,5266,5338,4905) := by
  rw [group6]
  rw [group6_38]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem group6_40 : group6 40 = (13939,4931,5404,5485,5034) := by
  rw [group6]
  rw [group6_39]
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
public theorem group6_41 : group6 41 = (9238,9236,5545,5614,5163) := by
  rw [group6]
  rw [group6_40]
  decide +kernel

end ThreeCubesResearch.CubicFiveCounts
