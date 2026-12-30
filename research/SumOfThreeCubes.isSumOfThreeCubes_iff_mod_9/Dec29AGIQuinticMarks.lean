import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Coprime.Lemmas

/-! Seven explicit quintic sections and their common denominators at three.
The generating norm identities are in Dec29AGIQuintic.lean. -/

namespace ThreeCubesResearch.AGI.QuinticMarks

set_option maxHeartbeats 2800000

def Good (n : ℤ) : Prop :=
  ∃ x y z q : ℤ, x^3 + y^3 + z^3 = n*q^3 ∧ IsCoprime (3 : ℤ) q

theorem rescale (a n : ℤ) (ha : IsCoprime (3 : ℤ) a)
    (h : Good (a^3*n)) : Good n := by
  obtain ⟨x,y,z,q,hg,hq⟩ := h
  refine ⟨x,y,z,a*q,?_,ha.mul_right hq⟩
  rw [hg]
  ring

theorem zero (w : ℤ) : Good (27*w + (0)) := by
  let x : ℤ := 19683*w^5 - 5103*w^4 + 1971*w^3 - 405*w^2 + 27*w - 1
  let y : ℤ := (-9*w*(27*w - 1)) - x
  let z : ℤ := 6561*w^4 - 1215*w^3 + 27*w^2 + 9*w
  let q : ℤ := -1215*w^3 + 198*w^2 - 24*w + 1
  refine ⟨x,y,z,q,?_,?_⟩
  · dsimp [x,y,z,q]
    ring
  · refine ⟨405*w^3 - 66*w^2 + 8*w,(1),?_⟩
    dsimp [q]
    ring

theorem nine (w : ℤ) : Good (27*w + (-9)) := by
  let x : ℤ := 19683*w^5 - 37908*w^4 + 30645*w^3 - 13068*w^2 + 2925*w - 272
  let y : ℤ := (-3*(3*w - 1)*(27*w - 10)) - x
  let z : ℤ := 6561*w^4 - 9963*w^3 + 5616*w^2 - 1386*w + 126
  let q : ℤ := -1215*w^3 + 1413*w^2 - 561*w + 76
  refine ⟨x,y,z,q,?_,?_⟩
  · dsimp [x,y,z,q]
    ring
  · refine ⟨405*w^3 - 471*w^2 + 187*w - 25,(1),?_⟩
    dsimp [q]
    ring

theorem one (w : ℤ) : Good (27*w + (-1)) := by
  let x : ℤ := 177147*w^5 - 78732*w^4 + 26973*w^3 - 6084*w^2 + 597*w - 24
  let y : ℤ := (-3*(27*w - 2)*(27*w - 1)) - x
  let z : ℤ := 59049*w^4 - 19683*w^3 + 1944*w^2 + 6*w - 2
  let q : ℤ := -10935*w^3 + 2997*w^2 - 393*w + 20
  refine ⟨x,y,z,q,?_,?_⟩
  · dsimp [x,y,z,q]
    ring
  · refine ⟨-3645*w^3 + 999*w^2 - 131*w + 7,(-1),?_⟩
    dsimp [q]
    ring

theorem two (w : ℤ) : Good (81*w + (43)) := by
  let x : ℤ := 854951367306276864*w^5 + 2249678177683020864*w^4 + 2375052010793338656*w^3 + 1257834808744674003*w^2 + 334386710902259874*w + 35731625176691408
  let y : ℤ := (-104221127816*(81*w + 16)*(81*w + 43)) - x
  let z : ℤ := 114457246658606592*w^4 + 228574917748695024*w^3 + 170188580499756702*w^2 + 55888580645172522*w + 6813252000566544
  let q : ℤ := 5055947573882400*w^3 + 8905484003967252*w^2 + 5152902971085558*w + 984871774684720
  refine ⟨x,y,z,q,?_,?_⟩
  · dsimp [x,y,z,q]
    ring
  · refine ⟨-1685315857960800*w^3 - 2968494667989084*w^2 - 1717634323695186*w - 328290591561573,(1),?_⟩
    dsimp [q]
    ring

theorem threeA (w : ℤ) : Good (81*w + (12)) := by
  let x : ℤ := 725594112*w^5 + 236685888*w^4 + 63759744*w^3 - 1421793*w^2 - 4548492*w - 537251
  let y : ℤ := (-17576*(27*w + 4)*(81*w + 11)) - x
  let z : ℤ := 393030144*w^4 + 122670288*w^3 + 20559474*w^2 + 5400486*w + 558376
  let q : ℤ := -30629664*w^3 - 6486948*w^2 + 38610*w + 78754
  refine ⟨x,y,z,q,?_,?_⟩
  · dsimp [x,y,z,q]
    ring
  · refine ⟨10209888*w^3 + 2162316*w^2 - 12870*w - 26251,(1),?_⟩
    dsimp [q]
    ring

theorem threeB (w : ℤ) : Good (81*w + (30)) := by
  let x : ℤ := 7148520419229*w^5 + 15482414396799*w^4 + 13278912697827*w^3 + 5640738510969*w^2 + 1187490512169*w + 99176317417
  let y : ℤ := (753571*(27*w + 10)*(81*w + 29)) - x
  let z : ℤ := -632182077891*w^4 - 1066288174497*w^3 - 671879699127*w^2 - 187402355595*w - 19521142550
  let q : ℤ := -45076222737*w^3 - 56753799102*w^2 - 23539082112*w - 3223340939
  refine ⟨x,y,z,q,?_,?_⟩
  · dsimp [x,y,z,q]
    ring
  · refine ⟨15025407579*w^3 + 18917933034*w^2 + 7846360704*w + 1074446980,(1),?_⟩
    dsimp [q]
    ring

theorem threeC (w : ℤ) : Good (81*w + (-6)) := by
  let x : ℤ := 57188163353832*w^5 - 1253910895188399*w^4 + 6374091075147117*w^3 + 8551437675269193*w^2 - 1472513996170233*w + 59570266829762
  let y : ℤ := (6631956279872*(27*w - 2)*(81*w - 7)) - x
  let z : ℤ := -522085137556752*w^4 + 7659442595543508*w^3 - 12167385926306688*w^2 + 1787417935416036*w - 68736667518904
  let q : ℤ := -205039105106220*w^3 + 3671777867034816*w^2 - 588733507396188*w + 23363693211320
  refine ⟨x,y,z,q,?_,?_⟩
  · dsimp [x,y,z,q]
    ring
  · refine ⟨-68346368368740*w^3 + 1223925955678272*w^2 - 196244502465396*w + 7787897737107,(-1),?_⟩
    dsimp [q]
    ring

theorem allLevels (n : ℤ) (h4 : n%9 ≠ 4) (h5 : n%9 ≠ 5) : Good n := by
  have hu (r : ℤ) (hr : r=1 ∨ r=2 ∨ r=4 ∨ r=5 ∨ r=7 ∨ r=8 ∨ r=10 ∨ r=11 ∨ r=13 ∨
      r= -1 ∨ r= -2 ∨ r= -4 ∨ r= -5 ∨ r= -7 ∨ r= -8 ∨ r= -10 ∨ r= -11 ∨ r= -13) :
      IsCoprime (3 : ℤ) r := by
    by_cases hc : r%3=1
    · exact ⟨-(r/3),1,by omega⟩
    · exact ⟨r/3+1,-1,by omega⟩
  obtain (hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr) :
    n%81=0 ∨ n%81=1 ∨ n%81=2 ∨ n%81=3 ∨ n%81=6 ∨ n%81=7 ∨ n%81=8 ∨ n%81=9 ∨ n%81=10 ∨ n%81=11 ∨ n%81=12 ∨ n%81=15 ∨ n%81=16 ∨ n%81=17 ∨ n%81=18 ∨ n%81=19 ∨ n%81=20 ∨ n%81=21 ∨ n%81=24 ∨ n%81=25 ∨ n%81=26 ∨ n%81=27 ∨ n%81=28 ∨ n%81=29 ∨ n%81=30 ∨ n%81=33 ∨ n%81=34 ∨ n%81=35 ∨ n%81=36 ∨ n%81=37 ∨ n%81=38 ∨ n%81=39 ∨ n%81=42 ∨ n%81=43 ∨ n%81=44 ∨ n%81=45 ∨ n%81=46 ∨ n%81=47 ∨ n%81=48 ∨ n%81=51 ∨ n%81=52 ∨ n%81=53 ∨ n%81=54 ∨ n%81=55 ∨ n%81=56 ∨ n%81=57 ∨ n%81=60 ∨ n%81=61 ∨ n%81=62 ∨ n%81=63 ∨ n%81=64 ∨ n%81=65 ∨ n%81=66 ∨ n%81=69 ∨ n%81=70 ∨ n%81=71 ∨ n%81=72 ∨ n%81=73 ∨ n%81=74 ∨ n%81=75 ∨ n%81=78 ∨ n%81=79 ∨ n%81=80 := by omega
  · apply rescale (1) n (hu _ (by decide))
    have he : (1 : ℤ)^3*n = 27*((3)*(n/81)+(0))+(0) := by norm_num; omega
    rw [he]
    exact zero _
  · apply rescale (-1) n (hu _ (by decide))
    have he : (-1 : ℤ)^3*n = 27*((-3)*(n/81)+(0))+(-1) := by norm_num; omega
    rw [he]
    exact one _
  · apply rescale (-7) n (hu _ (by decide))
    have he : (-7 : ℤ)^3*n = 81*((-343)*(n/81)+(-9))+(43) := by norm_num; omega
    rw [he]
    exact two _
  · apply rescale (4) n (hu _ (by decide))
    have he : (4 : ℤ)^3*n = 81*((64)*(n/81)+(2))+(30) := by norm_num; omega
    rw [he]
    exact threeB _
  · apply rescale (-1) n (hu _ (by decide))
    have he : (-1 : ℤ)^3*n = 81*((-1)*(n/81)+(0))+(-6) := by norm_num; omega
    rw [he]
    exact threeC _
  · apply rescale (4) n (hu _ (by decide))
    have he : (4 : ℤ)^3*n = 81*((64)*(n/81)+(5))+(43) := by norm_num; omega
    rw [he]
    exact two _
  · apply rescale (4) n (hu _ (by decide))
    have he : (4 : ℤ)^3*n = 27*((192)*(n/81)+(19))+(-1) := by norm_num; omega
    rw [he]
    exact one _
  · apply rescale (-1) n (hu _ (by decide))
    have he : (-1 : ℤ)^3*n = 27*((-3)*(n/81)+(0))+(-9) := by norm_num; omega
    rw [he]
    exact nine _
  · apply rescale (2) n (hu _ (by decide))
    have he : (2 : ℤ)^3*n = 27*((24)*(n/81)+(3))+(-1) := by norm_num; omega
    rw [he]
    exact one _
  · apply rescale (8) n (hu _ (by decide))
    have he : (8 : ℤ)^3*n = 81*((512)*(n/81)+(69))+(43) := by norm_num; omega
    rw [he]
    exact two _
  · apply rescale (1) n (hu _ (by decide))
    have he : (1 : ℤ)^3*n = 81*((1)*(n/81)+(0))+(12) := by norm_num; omega
    rw [he]
    exact threeA _
  · apply rescale (-4) n (hu _ (by decide))
    have he : (-4 : ℤ)^3*n = 81*((-64)*(n/81)+(-12))+(12) := by norm_num; omega
    rw [he]
    exact threeA _
  · apply rescale (10) n (hu _ (by decide))
    have he : (10 : ℤ)^3*n = 81*((1000)*(n/81)+(197))+(43) := by norm_num; omega
    rw [he]
    exact two _
  · apply rescale (-2) n (hu _ (by decide))
    have he : (-2 : ℤ)^3*n = 27*((-24)*(n/81)+(-5))+(-1) := by norm_num; omega
    rw [he]
    exact one _
  · apply rescale (1) n (hu _ (by decide))
    have he : (1 : ℤ)^3*n = 27*((3)*(n/81)+(1))+(-9) := by norm_num; omega
    rw [he]
    exact nine _
  · apply rescale (-4) n (hu _ (by decide))
    have he : (-4 : ℤ)^3*n = 27*((-192)*(n/81)+(-45))+(-1) := by norm_num; omega
    rw [he]
    exact one _
  · apply rescale (-13) n (hu _ (by decide))
    have he : (-13 : ℤ)^3*n = 81*((-2197)*(n/81)+(-543))+(43) := by norm_num; omega
    rw [he]
    exact two _
  · apply rescale (-2) n (hu _ (by decide))
    have he : (-2 : ℤ)^3*n = 81*((-8)*(n/81)+(-2))+(-6) := by norm_num; omega
    rw [he]
    exact threeC _
  · apply rescale (2) n (hu _ (by decide))
    have he : (2 : ℤ)^3*n = 81*((8)*(n/81)+(2))+(30) := by norm_num; omega
    rw [he]
    exact threeB _
  · apply rescale (-2) n (hu _ (by decide))
    have he : (-2 : ℤ)^3*n = 81*((-8)*(n/81)+(-3))+(43) := by norm_num; omega
    rw [he]
    exact two _
  · apply rescale (1) n (hu _ (by decide))
    have he : (1 : ℤ)^3*n = 27*((3)*(n/81)+(1))+(-1) := by norm_num; omega
    rw [he]
    exact one _
  · apply rescale (1) n (hu _ (by decide))
    have he : (1 : ℤ)^3*n = 27*((3)*(n/81)+(1))+(0) := by norm_num; omega
    rw [he]
    exact zero _
  · apply rescale (-1) n (hu _ (by decide))
    have he : (-1 : ℤ)^3*n = 27*((-3)*(n/81)+(-1))+(-1) := by norm_num; omega
    rw [he]
    exact one _
  · apply rescale (11) n (hu _ (by decide))
    have he : (11 : ℤ)^3*n = 81*((1331)*(n/81)+(476))+(43) := by norm_num; omega
    rw [he]
    exact two _
  · apply rescale (1) n (hu _ (by decide))
    have he : (1 : ℤ)^3*n = 81*((1)*(n/81)+(0))+(30) := by norm_num; omega
    rw [he]
    exact threeB _
  · apply rescale (-4) n (hu _ (by decide))
    have he : (-4 : ℤ)^3*n = 81*((-64)*(n/81)+(-26))+(-6) := by norm_num; omega
    rw [he]
    exact threeC _
  · apply rescale (-5) n (hu _ (by decide))
    have he : (-5 : ℤ)^3*n = 81*((-125)*(n/81)+(-53))+(43) := by norm_num; omega
    rw [he]
    exact two _
  · apply rescale (4) n (hu _ (by decide))
    have he : (4 : ℤ)^3*n = 27*((192)*(n/81)+(83))+(-1) := by norm_num; omega
    rw [he]
    exact one _
  · apply rescale (-1) n (hu _ (by decide))
    have he : (-1 : ℤ)^3*n = 27*((-3)*(n/81)+(-1))+(-9) := by norm_num; omega
    rw [he]
    exact nine _
  · apply rescale (2) n (hu _ (by decide))
    have he : (2 : ℤ)^3*n = 27*((24)*(n/81)+(11))+(-1) := by norm_num; omega
    rw [he]
    exact one _
  · apply rescale (-1) n (hu _ (by decide))
    have he : (-1 : ℤ)^3*n = 81*((-1)*(n/81)+(-1))+(43) := by norm_num; omega
    rw [he]
    exact two _
  · apply rescale (-2) n (hu _ (by decide))
    have he : (-2 : ℤ)^3*n = 81*((-8)*(n/81)+(-4))+(12) := by norm_num; omega
    rw [he]
    exact threeA _
  · apply rescale (2) n (hu _ (by decide))
    have he : (2 : ℤ)^3*n = 81*((8)*(n/81)+(4))+(12) := by norm_num; omega
    rw [he]
    exact threeA _
  · apply rescale (1) n (hu _ (by decide))
    have he : (1 : ℤ)^3*n = 81*((1)*(n/81)+(0))+(43) := by norm_num; omega
    rw [he]
    exact two _
  · apply rescale (-2) n (hu _ (by decide))
    have he : (-2 : ℤ)^3*n = 27*((-24)*(n/81)+(-13))+(-1) := by norm_num; omega
    rw [he]
    exact one _
  · apply rescale (1) n (hu _ (by decide))
    have he : (1 : ℤ)^3*n = 27*((3)*(n/81)+(2))+(-9) := by norm_num; omega
    rw [he]
    exact nine _
  · apply rescale (-4) n (hu _ (by decide))
    have he : (-4 : ℤ)^3*n = 27*((-192)*(n/81)+(-109))+(-1) := by norm_num; omega
    rw [he]
    exact one _
  · apply rescale (5) n (hu _ (by decide))
    have he : (5 : ℤ)^3*n = 81*((125)*(n/81)+(72))+(43) := by norm_num; omega
    rw [he]
    exact two _
  · apply rescale (4) n (hu _ (by decide))
    have he : (4 : ℤ)^3*n = 81*((64)*(n/81)+(38))+(-6) := by norm_num; omega
    rw [he]
    exact threeC _
  · apply rescale (-1) n (hu _ (by decide))
    have he : (-1 : ℤ)^3*n = 81*((-1)*(n/81)+(-1))+(30) := by norm_num; omega
    rw [he]
    exact threeB _
  · apply rescale (-11) n (hu _ (by decide))
    have he : (-11 : ℤ)^3*n = 81*((-1331)*(n/81)+(-855))+(43) := by norm_num; omega
    rw [he]
    exact two _
  · apply rescale (1) n (hu _ (by decide))
    have he : (1 : ℤ)^3*n = 27*((3)*(n/81)+(2))+(-1) := by norm_num; omega
    rw [he]
    exact one _
  · apply rescale (1) n (hu _ (by decide))
    have he : (1 : ℤ)^3*n = 27*((3)*(n/81)+(2))+(0) := by norm_num; omega
    rw [he]
    exact zero _
  · apply rescale (-1) n (hu _ (by decide))
    have he : (-1 : ℤ)^3*n = 27*((-3)*(n/81)+(-2))+(-1) := by norm_num; omega
    rw [he]
    exact one _
  · apply rescale (2) n (hu _ (by decide))
    have he : (2 : ℤ)^3*n = 81*((8)*(n/81)+(5))+(43) := by norm_num; omega
    rw [he]
    exact two _
  · apply rescale (-2) n (hu _ (by decide))
    have he : (-2 : ℤ)^3*n = 81*((-8)*(n/81)+(-6))+(30) := by norm_num; omega
    rw [he]
    exact threeB _
  · apply rescale (2) n (hu _ (by decide))
    have he : (2 : ℤ)^3*n = 81*((8)*(n/81)+(6))+(-6) := by norm_num; omega
    rw [he]
    exact threeC _
  · apply rescale (13) n (hu _ (by decide))
    have he : (13 : ℤ)^3*n = 81*((2197)*(n/81)+(1654))+(43) := by norm_num; omega
    rw [he]
    exact two _
  · apply rescale (4) n (hu _ (by decide))
    have he : (4 : ℤ)^3*n = 27*((192)*(n/81)+(147))+(-1) := by norm_num; omega
    rw [he]
    exact one _
  · apply rescale (-1) n (hu _ (by decide))
    have he : (-1 : ℤ)^3*n = 27*((-3)*(n/81)+(-2))+(-9) := by norm_num; omega
    rw [he]
    exact nine _
  · apply rescale (2) n (hu _ (by decide))
    have he : (2 : ℤ)^3*n = 27*((24)*(n/81)+(19))+(-1) := by norm_num; omega
    rw [he]
    exact one _
  · apply rescale (-10) n (hu _ (by decide))
    have he : (-10 : ℤ)^3*n = 81*((-1000)*(n/81)+(-803))+(43) := by norm_num; omega
    rw [he]
    exact two _
  · apply rescale (4) n (hu _ (by decide))
    have he : (4 : ℤ)^3*n = 81*((64)*(n/81)+(52))+(12) := by norm_num; omega
    rw [he]
    exact threeA _
  · apply rescale (-1) n (hu _ (by decide))
    have he : (-1 : ℤ)^3*n = 81*((-1)*(n/81)+(-1))+(12) := by norm_num; omega
    rw [he]
    exact threeA _
  · apply rescale (-8) n (hu _ (by decide))
    have he : (-8 : ℤ)^3*n = 81*((-512)*(n/81)+(-443))+(43) := by norm_num; omega
    rw [he]
    exact two _
  · apply rescale (-2) n (hu _ (by decide))
    have he : (-2 : ℤ)^3*n = 27*((-24)*(n/81)+(-21))+(-1) := by norm_num; omega
    rw [he]
    exact one _
  · apply rescale (1) n (hu _ (by decide))
    have he : (1 : ℤ)^3*n = 27*((3)*(n/81)+(3))+(-9) := by norm_num; omega
    rw [he]
    exact nine _
  · apply rescale (-4) n (hu _ (by decide))
    have he : (-4 : ℤ)^3*n = 27*((-192)*(n/81)+(-173))+(-1) := by norm_num; omega
    rw [he]
    exact one _
  · apply rescale (-4) n (hu _ (by decide))
    have he : (-4 : ℤ)^3*n = 81*((-64)*(n/81)+(-59))+(43) := by norm_num; omega
    rw [he]
    exact two _
  · apply rescale (1) n (hu _ (by decide))
    have he : (1 : ℤ)^3*n = 81*((1)*(n/81)+(1))+(-6) := by norm_num; omega
    rw [he]
    exact threeC _
  · apply rescale (-4) n (hu _ (by decide))
    have he : (-4 : ℤ)^3*n = 81*((-64)*(n/81)+(-62))+(30) := by norm_num; omega
    rw [he]
    exact threeB _
  · apply rescale (7) n (hu _ (by decide))
    have he : (7 : ℤ)^3*n = 81*((343)*(n/81)+(334))+(43) := by norm_num; omega
    rw [he]
    exact two _
  · apply rescale (1) n (hu _ (by decide))
    have he : (1 : ℤ)^3*n = 27*((3)*(n/81)+(3))+(-1) := by norm_num; omega
    rw [he]
    exact one _
#print axioms rescale
#print axioms zero
#print axioms nine
#print axioms one
#print axioms two
#print axioms threeA
#print axioms threeB
#print axioms threeC
#print axioms allLevels

end ThreeCubesResearch.AGI.QuinticMarks
