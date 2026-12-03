import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace ThreeCubesResearch.RadialMovingRootFlip
variable {R : Type*} [CommRing R]

def quartic (u : R) := 3*u^4-5*u^2+3

def sextic (u : R) := 3*u^6-3*u^5-6*u^4+17*u^3-6*u^2-3*u+3

def firstNum (u : R) := (u^2+u-1)*(3*u^6-3*u^5+5*u^3-3*u-3)

def secondNum (u : R) := (u^2-u-1)*(3*u^6+3*u^5-5*u^3+3*u-3)

def A (u : R) := 6*u^9+3*u^8-12*u^7+u^6+9*u^5-9*u^4-u^3+12*u^2-3*u-6

def B (u : R) := -3*u^8-6*u^7+3*u^6+7*u^5+7*u^4+3*u^3-6*u^2-3*u

/-- The doubled Fermat mark still defines a switch of the prescribed ratio. -/
theorem switch (u : R) :
    u^6*(4*u*quartic u)^3+4*(secondNum u)^3=(4*u*quartic u)^3+4*(firstNum u)^3 := by
  unfold quartic firstNum secondNum; ring

/-- The only potential inert-prime square correction outside the cubes is sextic. -/
theorem norm_factor (u : R) :
    (4*u*quartic u)^3+4*(firstNum u)^3 = sextic u*((A u)^2+3*(B u)^2) := by
  unfold quartic firstNum sextic A B; ring

theorem norm_coprime (u : R) :
    (153*u^7 + 228*u^6 - 219*u^5 - 135*u^4 - 274*u^3 - 46*u^2 + 195*u - 48)*A u +
    (306*u^8 - 3*u^7 - 510*u^6 + 381*u^5 + 163*u^4 - 510*u^3 + 270*u^2 + 389*u - 342)*B u = 288 := by
  unfold A B; ring

theorem sextic_norm_coprime (u : R) :
    (-128160*u^17 - 54828*u^16 + 409428*u^15 - 424896*u^14 - 868980*u^13 + 1628292*u^12 + 1263448*u^11 - 1463052*u^10 - 410916*u^9 + 194356*u^8 - 1500072*u^7 + 49860*u^6 + 2017228*u^5 - 310080*u^4 - 1002732*u^3 + 615444*u^2 + 220320*u - 217728)*sextic u +
    (10680*u^5 - 16791*u^4 - 11217*u^3 + 67513*u^2 - 61560*u + 25056)*((A u)^2+3*(B u)^2) = 248832 := by
  unfold sextic A B; ring

theorem sextic_den_coprime (u : R) :
    (33*u^4 - 45*u^3 - 79*u^2 + 48*u + 64)*sextic u +
    (-33*u^5 + 78*u^4 + 45*u^3 - 274*u^2 + 255*u + 16)*(u*quartic u) = 192 := by
  unfold sextic quartic; ring

theorem sextic_separable (u : R) :
    (3402*u^4 - 423*u^3 - 6204*u^2 + 5490*u + 3462)*sextic u +
    (-567*u^5 + 165*u^4 + 1479*u^3 - 2244*u^2 - 940*u + 742)*(18*u^5-15*u^4-24*u^3+51*u^2-12*u-3) = 8160 := by
  unfold sextic; ring

end ThreeCubesResearch.RadialMovingRootFlip
#print axioms ThreeCubesResearch.RadialMovingRootFlip.switch
#print axioms ThreeCubesResearch.RadialMovingRootFlip.norm_factor
#print axioms ThreeCubesResearch.RadialMovingRootFlip.norm_coprime
#print axioms ThreeCubesResearch.RadialMovingRootFlip.sextic_norm_coprime
#print axioms ThreeCubesResearch.RadialMovingRootFlip.sextic_den_coprime
#print axioms ThreeCubesResearch.RadialMovingRootFlip.sextic_separable
