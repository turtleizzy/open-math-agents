import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Algebra of two points with different pair sums on one radial plane. -/
namespace ThreeCubesResearch.PrescribedRadialIndependentMultipliers

variable {R : Type*} [CommRing R]

def pairSum (r u v : R) : R := u^2 - r*v^2
def firstDiff (r a b u v : R) : R := a*(u^2+r*v^2)+2*r*b*u*v
def secondDiff (r a b u v : R) : R := b*(u^2+r*v^2)+2*a*u*v

theorem seed (a r : R) :
    (a+r^2)^2-r*(1+r*a)^2=(a^2-r)*(1-r^3) := by ring

theorem conic (r a b u v : R) :
    firstDiff r a b u v ^ 2-r*secondDiff r a b u v ^ 2 =
    (a^2-r*b^2)*pairSum r u v ^ 2 := by
  unfold firstDiff secondDiff pairSum
  ring

theorem affine_level (l s w x y : R) (hx : 2*x=s+w) (hy : 2*y=s-w) :
    8*(x^3+y^3+(l*s)^3)=2*((1+4*l^3)*s^3+3*s*w^2) := by
  linear_combination (4*x^2+2*x*(s+w)+(s+w)^2)*hx +
    (4*y^2+2*y*(s-w)+(s-w)^2)*hy

theorem common_level (k s w h r : R)
    (hconic : 3*(w^2-r*h^2) = -k*(1-r^3)*s^2) :
    k*s^3+3*s*w^2 = k*(r*s)^3+3*(r*s)*h^2 := by
  linear_combination s*hconic

theorem three_quadratics (k s w h r : R)
    (hconic : 3*(w^2-r*h^2) = -k*(1-r^3)*s^2) :
    (1-r^3)*(k*s^3+3*s*w^2) = 3*r*s*(h-r*w)*(h+r*w) := by
  linear_combination s*hconic

theorem branch_discriminant (delta r plus minus : R)
    (h : plus*minus=delta*(1-r^3)) :
    (2*plus*minus-4*delta)^2-4*plus^2*minus^2=16*delta^2*r^3 := by
  linear_combination (-16*delta)*h

theorem local_chart (root a b u v : R) :
    firstDiff (root^2) a b u v + root*secondDiff (root^2) a b u v =
        (a+root*b)*(u+root*v)^2 ∧
    firstDiff (root^2) a b u v - root*secondDiff (root^2) a b u v =
        (a-root*b)*(u-root*v)^2 ∧
    pairSum (root^2) u v=(u+root*v)*(u-root*v) := by
  unfold firstDiff secondDiff pairSum
  constructor
  · ring
  constructor <;> ring

end ThreeCubesResearch.PrescribedRadialIndependentMultipliers

#print axioms ThreeCubesResearch.PrescribedRadialIndependentMultipliers.seed
#print axioms ThreeCubesResearch.PrescribedRadialIndependentMultipliers.conic
#print axioms ThreeCubesResearch.PrescribedRadialIndependentMultipliers.affine_level
#print axioms ThreeCubesResearch.PrescribedRadialIndependentMultipliers.common_level
#print axioms ThreeCubesResearch.PrescribedRadialIndependentMultipliers.three_quadratics
#print axioms ThreeCubesResearch.PrescribedRadialIndependentMultipliers.branch_discriminant
#print axioms ThreeCubesResearch.PrescribedRadialIndependentMultipliers.local_chart
