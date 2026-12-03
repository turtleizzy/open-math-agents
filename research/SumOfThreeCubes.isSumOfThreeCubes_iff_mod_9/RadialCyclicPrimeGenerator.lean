module

public import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Denominator and shape identities for cyclic generators on radial flex planes. -/
namespace ThreeCubesResearch.RadialCyclicPrimeGenerator

/-- The old source has pair sum `g * j * d^2` and pair difference `w / d`.
The integral mark has pair sum `h * j * d^2` and pair difference `v`. -/
public theorem flex_factors {R : Type*} [CommRing R] (n K j g h w v d : R)
    (old : 4*n = g^3*K + 3*j*g*w^2)
    (new : 4*n = h^3*K + 3*j*d^2*h*v^2) :
    4*n*(h^3-g^3) = 3*g*h*j*(h*w-g*d*v)*(h*w+g*d*v) := by
  linear_combination h^3*old - g^3*new

/-- The numerator of the triple pole is always exactly 3 times a unit at a
primitive slope congruent to 1 modulo 3. -/
public theorem cubic_at_one {R : Type*} [CommRing R] (b u : R) :
    b^3+3*(b+3*u)*b^2-(b+3*u)^3 = 3*(b^3-9*b*u^2-9*u^3) := by ring

/-- Cleared duplication scalar identities on a short Mordell model, with the
surface parameter relation `4t = -(1+3r)`. -/
public theorem double_ratios {R : Type*} [CommRing R] (r t : R) (h : 4*t= -(1+3*r)) :
    (1-8*t)*(1-r) = 4*(1+t)*(1+2*r) ∧
    (1+20*t-8*t^2)*(r-1)*(2*r+1)*(1-r) =
      8*(1+t)^2*(1+2*r)*(r^2+4*r+1) := by
  constructor
  · linear_combination -3*h
  · linear_combination (-3*(2*r + 1)*(4*r*t + r + 3))*h

end ThreeCubesResearch.RadialCyclicPrimeGenerator

#print axioms ThreeCubesResearch.RadialCyclicPrimeGenerator.flex_factors
#print axioms ThreeCubesResearch.RadialCyclicPrimeGenerator.cubic_at_one
#print axioms ThreeCubesResearch.RadialCyclicPrimeGenerator.double_ratios
