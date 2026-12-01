import FullWindowRows075
import FullWindowChecks000
import FullWindowChecks001
import FullWindowChecks002
import FullWindowChecks003
import FullWindowChecks004
import FullWindowChecks005
import FullWindowChecks006
import FullWindowChecks007
import FullWindowChecks008
import FullWindowChecks009
import FullWindowChecks010
import FullWindowChecks011
import FullWindowChecks012
import FullWindowChecks013
import FullWindowChecks014
import FullWindowChecks015
import FullWindowChecks016
import FullWindowChecks017
import FullWindowChecks018
import FullWindowChecks019
import FullWindowChecks020
import FullWindowChecks021
import FullWindowChecks022
import FullWindowChecks023
import FullWindowChecks024
import FullWindowChecks025
import FullWindowChecks026
import FullWindowChecks027
import FullWindowChecks028
import FullWindowChecks029
import FullWindowChecks030
import FullWindowChecks031
import FullWindowChecks032
import FullWindowChecks033
import FullWindowChecks034
import FullWindowChecks035
import FullWindowChecks036
import FullWindowChecks037
import FullWindowChecks038
import FullWindowChecks039
import FullWindowChecks040
import FullWindowChecks041
import FullWindowChecks042
import FullWindowChecks043
import FullWindowChecks044
import FullWindowChecks045
import FullWindowChecks046
import FullWindowChecks047
import FullWindowChecks048
import FullWindowChecks049
import FullWindowChecks050
import FullWindowChecks051
import FullWindowChecks052
import FullWindowChecks053
import FullWindowChecks054
import FullWindowChecks055
import FullWindowChecks056
import FullWindowChecks057
import FullWindowChecks058
import FullWindowChecks059
import FullWindowChecks060
import FullWindowChecks061
import FullWindowChecks062
import FullWindowChecks063
import FullWindowChecks064
import FullWindowChecks065
import FullWindowChecks066
import FullWindowChecks067
import FullWindowChecks068
import FullWindowChecks069
import FullWindowChecks070
import FullWindowChecks071
import FullWindowChecks072
import FullWindowChecks073
import FullWindowChecks074
import FullWindowChecks075

/-! Certification of every even input of the exact finite progression branch. -/
namespace GoldbachFinite

theorem all_finite_inputs : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1.H1 := by
  intro n hn hN he
  change filteredWeight n ≤ (1/5:ℝ)*n
  have evenLower : 50002 ≤ n := by obtain ⟨j,hj⟩ := he; omega
  have h : filteredWeight n ≤ (1/5:ℝ)*n := by
    by_cases h38 : n≤227062
    · by_cases h19 : n≤106496
      · by_cases h9 : n≤71526
        · by_cases h4 : n≤58624
          · by_cases h2 : n≤54142
            · by_cases h1 : n≤52030
              · exact (Shard000.range_of_rows Shard000.rows_ok (n:=n) (by omega) (by omega) he)
              · exact (Shard001.range_of_rows Shard001.rows_ok (n:=n) (by omega) (by omega) he)
            · by_cases h3 : n≤56340
              · exact (Shard002.range_of_rows Shard002.rows_ok (n:=n) (by omega) (by omega) he)
              · exact (Shard003.range_of_rows Shard003.rows_ok (n:=n) (by omega) (by omega) he)
          · by_cases h6 : n≤63480
            · by_cases h5 : n≤61004
              · exact (Shard004.range_of_rows Shard004.rows_ok (n:=n) (by omega) (by omega) he)
              · exact (Shard005.range_of_rows Shard005.rows_ok (n:=n) (by omega) (by omega) he)
            · by_cases h7 : n≤66056
              · exact (Shard006.range_of_rows Shard006.rows_ok (n:=n) (by omega) (by omega) he)
              · by_cases h8 : n≤68736
                · exact (Shard007.range_of_rows Shard007.rows_ok (n:=n) (by omega) (by omega) he)
                · exact (Shard008.range_of_rows Shard008.rows_ok (n:=n) (by omega) (by omega) he)
        · by_cases h14 : n≤87270
          · by_cases h11 : n≤77450
            · by_cases h10 : n≤74430
              · exact (Shard009.range_of_rows Shard009.rows_ok (n:=n) (by omega) (by omega) he)
              · exact (Shard010.range_of_rows Shard010.rows_ok (n:=n) (by omega) (by omega) he)
            · by_cases h12 : n≤80594
              · exact (Shard011.range_of_rows Shard011.rows_ok (n:=n) (by omega) (by omega) he)
              · by_cases h13 : n≤83866
                · exact (Shard012.range_of_rows Shard012.rows_ok (n:=n) (by omega) (by omega) he)
                · exact (Shard013.range_of_rows Shard013.rows_ok (n:=n) (by omega) (by omega) he)
          · by_cases h16 : n≤94504
            · by_cases h15 : n≤90814
              · exact (Shard014.range_of_rows Shard014.rows_ok (n:=n) (by omega) (by omega) he)
              · exact (Shard015.range_of_rows Shard015.rows_ok (n:=n) (by omega) (by omega) he)
            · by_cases h17 : n≤98344
              · exact (Shard016.range_of_rows Shard016.rows_ok (n:=n) (by omega) (by omega) he)
              · by_cases h18 : n≤102340
                · exact (Shard017.range_of_rows Shard017.rows_ok (n:=n) (by omega) (by omega) he)
                · exact (Shard018.range_of_rows Shard018.rows_ok (n:=n) (by omega) (by omega) he)
      · by_cases h28 : n≤152426
        · by_cases h23 : n≤124894
          · by_cases h21 : n≤115326
            · by_cases h20 : n≤110822
              · exact (Shard019.range_of_rows Shard019.rows_ok (n:=n) (by omega) (by omega) he)
              · exact (Shard020.range_of_rows Shard020.rows_ok (n:=n) (by omega) (by omega) he)
            · by_cases h22 : n≤120014
              · exact (Shard021.range_of_rows Shard021.rows_ok (n:=n) (by omega) (by omega) he)
              · exact (Shard022.range_of_rows Shard022.rows_ok (n:=n) (by omega) (by omega) he)
          · by_cases h25 : n≤135252
            · by_cases h24 : n≤129970
              · exact (Shard023.range_of_rows Shard023.rows_ok (n:=n) (by omega) (by omega) he)
              · exact (Shard024.range_of_rows Shard024.rows_ok (n:=n) (by omega) (by omega) he)
            · by_cases h26 : n≤140750
              · exact (Shard025.range_of_rows Shard025.rows_ok (n:=n) (by omega) (by omega) he)
              · by_cases h27 : n≤146470
                · exact (Shard026.range_of_rows Shard026.rows_ok (n:=n) (by omega) (by omega) he)
                · exact (Shard027.range_of_rows Shard027.rows_ok (n:=n) (by omega) (by omega) he)
        · by_cases h33 : n≤186030
          · by_cases h30 : n≤165068
            · by_cases h29 : n≤158620
              · exact (Shard028.range_of_rows Shard028.rows_ok (n:=n) (by omega) (by omega) he)
              · exact (Shard029.range_of_rows Shard029.rows_ok (n:=n) (by omega) (by omega) he)
            · by_cases h31 : n≤171778
              · exact (Shard030.range_of_rows Shard030.rows_ok (n:=n) (by omega) (by omega) he)
              · by_cases h32 : n≤178762
                · exact (Shard031.range_of_rows Shard031.rows_ok (n:=n) (by omega) (by omega) he)
                · exact (Shard032.range_of_rows Shard032.rows_ok (n:=n) (by omega) (by omega) he)
          · by_cases h35 : n≤201468
            · by_cases h34 : n≤193596
              · exact (Shard033.range_of_rows Shard033.rows_ok (n:=n) (by omega) (by omega) he)
              · exact (Shard034.range_of_rows Shard034.rows_ok (n:=n) (by omega) (by omega) he)
            · by_cases h36 : n≤209660
              · exact (Shard035.range_of_rows Shard035.rows_ok (n:=n) (by omega) (by omega) he)
              · by_cases h37 : n≤218188
                · exact (Shard036.range_of_rows Shard036.rows_ok (n:=n) (by omega) (by omega) he)
                · exact (Shard037.range_of_rows Shard037.rows_ok (n:=n) (by omega) (by omega) he)
    · by_cases h57 : n≤484356
      · by_cases h47 : n≤325066
        · by_cases h42 : n≤266314
          · by_cases h40 : n≤245904
            · by_cases h39 : n≤236296
              · exact (Shard038.range_of_rows Shard038.rows_ok (n:=n) (by omega) (by omega) he)
              · exact (Shard039.range_of_rows Shard039.rows_ok (n:=n) (by omega) (by omega) he)
            · by_cases h41 : n≤255906
              · exact (Shard040.range_of_rows Shard040.rows_ok (n:=n) (by omega) (by omega) he)
              · exact (Shard041.range_of_rows Shard041.rows_ok (n:=n) (by omega) (by omega) he)
          · by_cases h44 : n≤288418
            · by_cases h43 : n≤277146
              · exact (Shard042.range_of_rows Shard042.rows_ok (n:=n) (by omega) (by omega) he)
              · exact (Shard043.range_of_rows Shard043.rows_ok (n:=n) (by omega) (by omega) he)
            · by_cases h45 : n≤300150
              · exact (Shard044.range_of_rows Shard044.rows_ok (n:=n) (by omega) (by omega) he)
              · by_cases h46 : n≤312362
                · exact (Shard045.range_of_rows Shard045.rows_ok (n:=n) (by omega) (by omega) he)
                · exact (Shard046.range_of_rows Shard046.rows_ok (n:=n) (by omega) (by omega) he)
        · by_cases h52 : n≤396794
          · by_cases h49 : n≤352052
            · by_cases h48 : n≤338290
              · exact (Shard047.range_of_rows Shard047.rows_ok (n:=n) (by omega) (by omega) he)
              · exact (Shard048.range_of_rows Shard048.rows_ok (n:=n) (by omega) (by omega) he)
            · by_cases h50 : n≤366374
              · exact (Shard049.range_of_rows Shard049.rows_ok (n:=n) (by omega) (by omega) he)
              · by_cases h51 : n≤381280
                · exact (Shard050.range_of_rows Shard050.rows_ok (n:=n) (by omega) (by omega) he)
                · exact (Shard051.range_of_rows Shard051.rows_ok (n:=n) (by omega) (by omega) he)
          · by_cases h54 : n≤429738
            · by_cases h53 : n≤412936
              · exact (Shard052.range_of_rows Shard052.rows_ok (n:=n) (by omega) (by omega) he)
              · exact (Shard053.range_of_rows Shard053.rows_ok (n:=n) (by omega) (by omega) he)
            · by_cases h55 : n≤447222
              · exact (Shard054.range_of_rows Shard054.rows_ok (n:=n) (by omega) (by omega) he)
              · by_cases h56 : n≤465420
                · exact (Shard055.range_of_rows Shard055.rows_ok (n:=n) (by omega) (by omega) he)
                · exact (Shard056.range_of_rows Shard056.rows_ok (n:=n) (by omega) (by omega) he)
      · by_cases h66 : n≤693534
        · by_cases h61 : n≤568136
          · by_cases h59 : n≤524574
            · by_cases h58 : n≤504064
              · exact (Shard057.range_of_rows Shard057.rows_ok (n:=n) (by omega) (by omega) he)
              · exact (Shard058.range_of_rows Shard058.rows_ok (n:=n) (by omega) (by omega) he)
            · by_cases h60 : n≤545920
              · exact (Shard059.range_of_rows Shard059.rows_ok (n:=n) (by omega) (by omega) he)
              · exact (Shard060.range_of_rows Shard060.rows_ok (n:=n) (by omega) (by omega) he)
          · by_cases h63 : n≤615314
            · by_cases h62 : n≤591254
              · exact (Shard061.range_of_rows Shard061.rows_ok (n:=n) (by omega) (by omega) he)
              · exact (Shard062.range_of_rows Shard062.rows_ok (n:=n) (by omega) (by omega) he)
            · by_cases h64 : n≤640354
              · exact (Shard063.range_of_rows Shard063.rows_ok (n:=n) (by omega) (by omega) he)
              · by_cases h65 : n≤666412
                · exact (Shard064.range_of_rows Shard064.rows_ok (n:=n) (by omega) (by omega) he)
                · exact (Shard065.range_of_rows Shard065.rows_ok (n:=n) (by omega) (by omega) he)
        · by_cases h71 : n≤846616
          · by_cases h68 : n≤751128
            · by_cases h67 : n≤721756
              · exact (Shard066.range_of_rows Shard066.rows_ok (n:=n) (by omega) (by omega) he)
              · exact (Shard067.range_of_rows Shard067.rows_ok (n:=n) (by omega) (by omega) he)
            · by_cases h69 : n≤781696
              · exact (Shard068.range_of_rows Shard068.rows_ok (n:=n) (by omega) (by omega) he)
              · by_cases h70 : n≤813508
                · exact (Shard069.range_of_rows Shard069.rows_ok (n:=n) (by omega) (by omega) he)
                · exact (Shard070.range_of_rows Shard070.rows_ok (n:=n) (by omega) (by omega) he)
          · by_cases h73 : n≤916926
            · by_cases h72 : n≤881070
              · exact (Shard071.range_of_rows Shard071.rows_ok (n:=n) (by omega) (by omega) he)
              · exact (Shard072.range_of_rows Shard072.rows_ok (n:=n) (by omega) (by omega) he)
            · by_cases h74 : n≤954242
              · exact (Shard073.range_of_rows Shard073.rows_ok (n:=n) (by omega) (by omega) he)
              · by_cases h75 : n≤993078
                · exact (Shard074.range_of_rows Shard074.rows_ok (n:=n) (by omega) (by omega) he)
                · exact (Shard075.range_of_rows Shard075.rows_ok (n:=n) (by omega) (by omega) he)
  exact h

theorem original_step_of_ordinary_H2 : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1.H2 →
    OMA.R_GoldbachConjecture_goldbach_R2_H2_R1.H2 :=
  OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1.main all_finite_inputs

#print axioms GoldbachFinite.all_finite_inputs
#print axioms GoldbachFinite.original_step_of_ordinary_H2
end GoldbachFinite
