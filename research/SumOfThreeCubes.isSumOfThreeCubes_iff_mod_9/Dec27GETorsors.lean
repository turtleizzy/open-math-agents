import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Marking two reciprocal twists by diagonal cubic torsors. -/
namespace ThreeCubesResearch.Dec27GE.Torsors
variable {R : Type*} [CommRing R] {p l A B C E : R}
    (h : l*A^3+p*B^3=1) (k : l^2*C^3+p^2*E^3=1)

include h k in
theorem coefficients :
    (l*A*C)^3+(p*B*E)^3+l*p^2*(A*E)^3+p*l^2*(B*C)^3=1 := by
  linear_combination (l^2*C^3+p^2*E^3)*h+k

include h k in
theorem gap :
    l*A^3-l^2*C^3=l*p^2*(A*E)^3-p*l^2*(B*C)^3 := by
  linear_combination l^2*C^3*h-l*A^3*k

include h in
theorem mark :
    l*A^3*(1-l*A^3)=p*l*(A*B)^3 := by
  linear_combination -l*A^3*h

include h k in
theorem lift :
    (l*A*C)^3=(l*A^3)*(l^2*C^3) ∧
    (p*B*E)^3=(1-l*A^3)*(1-l^2*C^3) := by
  constructor
  · ring
  · linear_combination p^2*E^3*h+(1-l*A^3)*k

theorem triple (a b u : R) (hu : u^3=a*b) :
    (-a^3+3*a^2*b+6*a*b^2+b^3)^3+(a^3+6*a^2*b+3*a*b^2-b^3)^3=
       (a+b)*(3*u*(a^2+a*b+b^2))^3 := by
  linear_combination -27*(a+b)*(a^2+a*b+b^2)^3*hu

theorem root (t : R) : (3*t-1)*(1-(3*t-1))=9*t*(1-t)-2 := by ring

theorem normalized (t : R) :
    (3*t^3-9*t^2+6*t-1)^3+(-3*t^3+3*t-1)^3=
       (9*t*(1-t)-2)*(3*t^2-3*t+1)^3 := by ring

theorem unit (t : ℤ) :
    (3*t^3-9*t^2+6*t-1)%3=2 ∧ (-3*t^3+3*t-1)%3=2 ∧
    (3*t^2-3*t+1)%3=1 ∧ (9*t*(1-t)-2)%9=7 := by
  rw [show 9*t*(1-t)-2=9*(t*(1-t))-2 by ring]
  omega

end ThreeCubesResearch.Dec27GE.Torsors
#print axioms ThreeCubesResearch.Dec27GE.Torsors.coefficients
#print axioms ThreeCubesResearch.Dec27GE.Torsors.gap
#print axioms ThreeCubesResearch.Dec27GE.Torsors.mark
#print axioms ThreeCubesResearch.Dec27GE.Torsors.lift
#print axioms ThreeCubesResearch.Dec27GE.Torsors.triple
#print axioms ThreeCubesResearch.Dec27GE.Torsors.root
#print axioms ThreeCubesResearch.Dec27GE.Torsors.normalized
#print axioms ThreeCubesResearch.Dec27GE.Torsors.unit
