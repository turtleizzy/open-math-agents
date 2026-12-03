import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Coprime.Lemmas

/-! Three integral third intersections at the original quadratic level.
The four homogeneous marks have integral polynomial coordinates. -/
namespace ThreeCubesResearch.HardQuadraticSecant

structure Mark (R : Type*) where
  x : R
  y : R
  z : R
  den : R

def On {R : Type*} [CommRing R] (n : R) (P : Mark R) : Prop :=
  P.x^3+P.y^3+P.z^3=n*P.den^3

def Aligned {R : Type*} [CommRing R] (A B T : Mark R) : Prop :=
  (A.x*T.den-T.x*A.den)*(B.y*T.den-T.y*B.den) =
    (A.y*T.den-T.y*A.den)*(B.x*T.den-T.x*B.den) ∧
  (A.x*T.den-T.x*A.den)*(B.z*T.den-T.z*B.den) =
    (A.z*T.den-T.z*A.den)*(B.x*T.den-T.x*B.den) ∧
  (A.y*T.den-T.y*A.den)*(B.z*T.den-T.z*B.den) =
    (A.z*T.den-T.z*A.den)*(B.y*T.den-T.y*B.den)

def level {R : Type*} [CommRing R] (v : R) : R := 3-18*v^2

def cubic {R : Type*} [CommRing R] (v : R) : Mark R :=
  ⟨1 - 3*v + 48*v^3,
   1 + 3*v - 48*v^3,
   1 - 24*v^2,
   1⟩

def quartic {R : Type*} [CommRing R] (v : R) : Mark R :=
  ⟨(-5) + 18*v^2 + 24*v^3 + 9*v^4,
   4 + 3*v - 18*v^2 - 24*v^3 - 9*v^4,
   4 - 3*v - 15*v^2 - 9*v^3,
   1⟩

def otherQuartic {R : Type*} [CommRing R] (v : R) : Mark R :=
  ⟨(-5) + 18*v^2 - 24*v^3 + 9*v^4,
   4 - 3*v - 18*v^2 + 24*v^3 - 9*v^4,
   4 + 3*v - 15*v^2 + 9*v^3,
   1⟩

def origin {R : Type*} [CommRing R] (v : R) : Mark R :=
  ⟨(-2) - 3*v + 6*v^2 - 14*v^3 + 123*v^4 + 192*v^5 - 266*v^6 - 672*v^7 - 288*v^8,
   (-2) - 9*v + 36*v^2 + 140*v^3 - 231*v^4 - 516*v^5 + 266*v^6 + 672*v^7 + 288*v^8,
   (-2) + 3*v + 57*v^2 - 33*v^3 - 390*v^4 + 18*v^5 + 720*v^6 + 432*v^7,
   (-2) - 3*v + 17*v^2 + v^3 - 22*v^4 + 30*v^5⟩

def left {R : Type*} [CommRing R] (v : R) : Mark R :=
  ⟨27 - 1206*v^2 + 1696*v^3 + 21093*v^4 - 62544*v^5 - 180508*v^6 + 857760*v^7 + 793716*v^8 - 5609792*v^9 - 1948032*v^10 + 18759168*v^11 + 2462208*v^12 - 27058176*v^13 - 6635520*v^14 + 13271040*v^15 + 7962624*v^16,
   (-189*v) + 8158*v^3 - 2385*v^4 - 135084*v^5 + 76340*v^6 + 1054920*v^7 - 844788*v^8 - 3709376*v^9 + 3766656*v^10 + 3580416*v^11 - 6001152*v^12 + 5824512*v^13 + 6635520*v^14 - 13271040*v^15 - 7962624*v^16,
   (-27) + 1206*v^2 + 1048*v^3 - 20652*v^4 - 40104*v^5 + 197720*v^6 + 580176*v^7 - 1444416*v^8 - 3881408*v^9 + 7719936*v^10 + 11799552*v^11 - 20219904*v^12 - 18413568*v^13 + 18579456*v^14 + 15925248*v^15,
   (-63*v) + 27*v^2 + 3067*v^3 - 1692*v^4 - 50988*v^5 + 39740*v^6 + 327396*v^7 - 364224*v^8 - 523136*v^9 + 943104*v^10 - 1078272*v^11 - 442368*v^12 + 2654208*v^13⟩

def right {R : Type*} [CommRing R] (v : R) : Mark R :=
  ⟨(-216) + 8640*v^2 - 1755*v^3 - 128052*v^4 + 29079*v^5 + 907631*v^6 + 10575*v^7 - 3519381*v^8 - 1481728*v^9 + 7464459*v^10 + 6915960*v^11 - 6442086*v^12 - 11962512*v^13 - 2670732*v^14 + 5846256*v^15 + 5417928*v^16 + 1959552*v^17 + 279936*v^18,
   (-216) - 648*v + 6372*v^2 + 18117*v^3 - 78318*v^4 - 194355*v^5 + 473075*v^6 + 997833*v^7 - 1042221*v^8 - 3048874*v^9 - 494535*v^10 + 4077900*v^11 + 5381742*v^12 + 1921752*v^13 - 4036068*v^14 - 7304256*v^15 - 5417928*v^16 - 1959552*v^17 - 279936*v^18,
   (-216) + 648*v + 6696*v^2 - 23085*v^3 - 74025*v^4 + 282564*v^5 + 409787*v^6 - 1512336*v^7 - 1829877*v^8 + 4137839*v^9 + 6397506*v^10 - 4469934*v^11 - 12868092*v^12 - 3913596*v^13 + 9013032*v^14 + 10188504*v^15 + 4339008*v^16 + 699840*v^17,
   (-216) + 5508*v^2 - 2889*v^3 - 45405*v^4 + 38124*v^5 + 118031*v^6 - 104508*v^7 - 41601*v^8 + 250439*v^9 - 355398*v^10 - 853326*v^11 + 194724*v^12 + 1222452*v^13 + 876744*v^14 + 204120*v^15⟩

def conjugate {R : Type*} [CommRing R] (v : R) : Mark R :=
  ⟨(-8) + 312*v^2 - 145*v^3 - 3768*v^4 + 4164*v^5 + 15565*v^6 - 29076*v^7 - 9666*v^8 + 62835*v^9 - 38772*v^10 - 37314*v^11 + 33129*v^12 + 11664*v^13 - 11664*v^14,
   (-8) - 24*v + 132*v^2 + 599*v^3 - 954*v^4 - 6402*v^5 + 7387*v^6 + 26844*v^7 - 32418*v^8 - 35025*v^9 + 32454*v^10 + 37800*v^11 - 33129*v^12 - 11664*v^13 + 11664*v^14,
   (-8) + 24*v + 144*v^2 - 943*v^3 - 327*v^4 + 10173*v^5 - 8054*v^6 - 38214*v^7 + 49404*v^8 + 35613*v^9 - 62883*v^10 - 6885*v^11 + 29160*v^12 - 5832*v^13,
   (-8) + 132*v^2 - 187*v^3 - 447*v^4 + 1977*v^5 - 2438*v^6 - 3858*v^7 + 10764*v^8 - 4239*v^9 - 567*v^10 + 243*v^11⟩

theorem cubic_on {R : Type*} [CommRing R] (v : R) : On (level v) (cubic v) := by
  unfold On level cubic
  ring

theorem quartic_on {R : Type*} [CommRing R] (v : R) : On (level v) (quartic v) := by
  unfold On level quartic
  ring

theorem otherQuartic_on {R : Type*} [CommRing R] (v : R) : On (level v) (otherQuartic v) := by
  unfold On level otherQuartic
  ring

theorem origin_on {R : Type*} [CommRing R] (v : R) : On (level v) (origin v) := by
  unfold On level origin
  ring

theorem left_on {R : Type*} [CommRing R] (v : R) : On (level v) (left v) := by
  unfold On level left
  ring

theorem right_on {R : Type*} [CommRing R] (v : R) : On (level v) (right v) := by
  unfold On level right
  ring

theorem conjugate_on {R : Type*} [CommRing R] (v : R) : On (level v) (conjugate v) := by
  unfold On level conjugate
  ring

theorem left_chord {R : Type*} [CommRing R] (v : R) :
    Aligned (origin v) (left v) (cubic v) := by
  unfold Aligned origin left cubic
  constructor
  · ring
  constructor <;> ring

theorem right_chord {R : Type*} [CommRing R] (v : R) :
    Aligned (origin v) (right v) (quartic v) := by
  unfold Aligned origin right quartic
  constructor
  · ring
  constructor <;> ring

theorem conjugate_chord {R : Type*} [CommRing R] (v : R) :
    Aligned (origin v) (conjugate v) (otherQuartic v) := by
  unfold Aligned origin conjugate otherQuartic
  constructor
  · ring
  constructor <;> ring

end ThreeCubesResearch.HardQuadraticSecant
