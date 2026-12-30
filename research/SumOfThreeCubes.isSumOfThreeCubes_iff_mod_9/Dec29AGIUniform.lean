import RichmondTwoChordAvoidance
import Mathlib.Tactic

/-! A single homogeneous chord, with a uniformly nonzero denominator
polynomial after reduction at all ordinary primes. -/
namespace ThreeCubesResearch.AGI.Uniform
open ThreeCubesResearch.CubicPath

set_option maxRecDepth 100000
set_option maxHeartbeats 3500000

namespace Seed

def row1 (s : ℤ) : Point ℤ := ![
  85184 +
    (12640)*s^1 +
    (9552)*s^2 +
    (-212)*s^3 +
    (-1)*s^4,
  -85184 +
    (-28192)*s^1 +
    (6000)*s^2 +
    (212)*s^3 +
    (1)*s^4,
  (-59616)*s^1 +
    (-1296)*s^2 +
    (-324)*s^3,
  -69696 +
    (12096)*s^1 +
    (-3672)*s^2 +
    (36)*s^3]

theorem level1 (s : ℤ) : On (1*s) (row1 s) := by
  simp [On,row1]
  ring


theorem mark1_1 :
    let q := row1 1
    (∀ i, q i % 3^7 = 0) ∧ q 3 % 3^8 ≠ 0 ∧ (q 0+q 2) % 3^9 ≠ 0 := by
  decide +kernel

theorem zero1 :
    row1 0 0 = 85184 ∧ row1 0 1 = -85184 ∧ row1 0 2 = 0 := by
  decide +kernel

def row2 (s : ℤ) : Point ℤ := ![
  1331 +
    (3495)*s^1 +
    (-654)*s^2 +
    (97)*s^3 +
    (3)*s^4 +
    (3)*s^5 +
    (-1)*s^6,
  -1331 +
    (3066)*s^1 +
    (654)*s^2 +
    (-97)*s^3 +
    (-3)*s^4 +
    (-3)*s^5 +
    (1)*s^6,
  (648)*s^1 +
    (-972)*s^2 +
    (486)*s^3 +
    (-81)*s^4,
  3267 +
    (351)*s^1 +
    (1134)*s^2 +
    (-297)*s^3 +
    (27)*s^4]

theorem level2 (s : ℤ) : On (1*s) (row2 s) := by
  simp [On,row2]
  ring


theorem mark2_2 :
    let q := row2 2
    (∀ i, q i % 3^8 = 0) ∧ q 3 % 3^9 ≠ 0 ∧ (q 0+q 2) % 3^9 ≠ 0 := by
  decide +kernel

theorem zero2 :
    row2 0 0 = 1331 ∧ row2 0 1 = -1331 ∧ row2 0 2 = 0 := by
  decide +kernel

def row3 (s : ℤ) : Point ℤ := ![
  -4662617113933813696312 +
    (-65267571866530876857)*s^1 +
    (17051545842795611133)*s^2 +
    (409850597217744697)*s^3 +
    (-12830761147477581)*s^4 +
    (-672826651085106)*s^5 +
    (15963036880314)*s^6 +
    (53382903066)*s^7 +
    (-1599074010)*s^8 +
    (364171)*s^9 +
    (63081)*s^10 +
    (-51)*s^11 +
    (-1)*s^12,
  4662617113933813696312 +
    (193451732634991876857)*s^1 +
    (-18621147811389011133)*s^2 +
    (-545761679890548793)*s^3 +
    (18762425971744077)*s^4 +
    (627803422086834)*s^5 +
    (-16657120867386)*s^6 +
    (-34994819610)*s^7 +
    (1778627034)*s^8 +
    (366773)*s^9 +
    (-64809)*s^10 +
    (51)*s^11 +
    (1)*s^12,
  (393872496266536262388)*s^1 +
    (2143481335209536616)*s^2 +
    (-539930957070974364)*s^3 +
    (-8339250815132832)*s^4 +
    (679244439952008)*s^5 +
    (-6106429924560)*s^6 +
    (-101304322488)*s^7 +
    (544524768)*s^8 +
    (4344516)*s^9 +
    (-17496)*s^10 +
    (-108)*s^11,
  1407228505211412584400 +
    (20284309227229348980)*s^1 +
    (-878215768341793224)*s^2 +
    (-83272259691496764)*s^3 +
    (2393420382751104)*s^4 +
    (15085806720264)*s^5 +
    (89118075600)*s^6 +
    (-10966767480)*s^7 +
    (-27741456)*s^8 +
    (625092)*s^9 +
    (312)*s^10 +
    (-12)*s^11]

theorem level3 (s : ℤ) : On (3*s) (row3 s) := by
  simp [On,row3]
  ring


theorem mark3_1 :
    let q := row3 1
    (∀ i, q i % 3^7 = 0) ∧ q 3 % 3^8 ≠ 0 ∧ (q 0+q 2) % 3^8 ≠ 0 := by
  decide +kernel

theorem mark3_4 :
    let q := row3 4
    (∀ i, q i % 3^7 = 0) ∧ q 3 % 3^8 ≠ 0 ∧ (q 0+q 2) % 3^8 ≠ 0 := by
  decide +kernel

theorem mark3_7 :
    let q := row3 7
    (∀ i, q i % 3^7 = 0) ∧ q 3 % 3^8 ≠ 0 ∧ (q 0+q 2) % 3^8 ≠ 0 := by
  decide +kernel

theorem zero3 :
    row3 0 0 = -4662617113933813696312 ∧ row3 0 1 = 4662617113933813696312 ∧ row3 0 2 = 0 := by
  decide +kernel

def row9 (s : ℤ) : Point ℤ := ![
  -1 +
    (3)*s^1 +
    (-1)*s^3,
  1 +
    (1)*s^3,
  (3)*s^1 +
    (-3)*s^2,
  1 +
    (-1)*s^1 +
    (1)*s^2]

theorem level9 (s : ℤ) : On (9*s) (row9 s) := by
  simp [On,row9]
  ring


theorem mark9_0 :
    let q := row9 0
    (∀ i, q i % 3^0 = 0) ∧ q 3 % 3^1 ≠ 0 ∧ (q 0+q 2) % 3^1 ≠ 0 := by
  decide +kernel


theorem mark9_1 :
    let q := row9 1
    (∀ i, q i % 3^0 = 0) ∧ q 3 % 3^1 ≠ 0 ∧ (q 0+q 2) % 3^1 ≠ 0 := by
  decide +kernel

theorem zero9 :
    row9 0 0 = -1 ∧ row9 0 1 = 1 ∧ row9 0 2 = 0 := by
  decide +kernel

end Seed

#print axioms Seed.level1
#print axioms Seed.level2
#print axioms Seed.level3
#print axioms Seed.level9
#print axioms Seed.mark1_1
#print axioms Seed.mark2_2
#print axioms Seed.mark3_1
#print axioms Seed.mark3_4
#print axioms Seed.mark3_7
#print axioms Seed.mark9_0
#print axioms Seed.mark9_1
end ThreeCubesResearch.AGI.Uniform
