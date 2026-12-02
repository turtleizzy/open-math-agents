import Mathlib.Tactic

/-! A small auxiliary polynomial near the triple point of intersection with
the line at infinity on the fixed-pair-sum prime-direction chart. -/
namespace ThreeCubesResearch.PrimeDirectionRunge

theorem polar_division {R : Type*} [CommRing R] (x s y α j l b z q : R)
    (curve : (α*x)*q=j*(l*(x+s)^2-2*b*(x+s)+3*b+3*z*y^2-j)) :
    x*(α*q-j*(l*x+2*l*s-2*b))=j*(l*s^2-2*b*s+3*b+3*z*y^2-j) := by
  linear_combination curve

/-- After both high weighted terms cancel, every term on the right has
weight at most five in x,y,Y of weights 3,2,1. -/
theorem quartic_remainder {R : Type*} [CommRing R]
    (x y T Y j c d e A B C₂ C₁ C₀ : R)
    (polar : x*T=j*(c*y^2+d*y+e))
    (cubic : x^2+3*y^3= -A*x*y-B*x-C₂*y^2-C₁*y-C₀+Y) :
    x^2*(9*T^2+3*c^2*j^2*y+3*c*A*j*T+(6*c*d-c^2*C₂)*j^2) =
    j^2*(9*((d^2+2*c*e)*y^2+2*d*e*y+e^2)+3*c*(A*d-c*B)*x*y+
      3*c*A*e*x-3*c^2*C₁*y^2-3*c^2*C₀*y+3*c^2*y*Y+
      (6*c*d-c^2*C₂)*(-A*x*y-B*x-C₂*y^2-C₁*y-C₀+Y)) := by
  linear_combination
    (9*(x*T+j*(c*y^2+d*y+e))+3*c*A*j*x)*polar +
    (j^2*(3*c^2*y+6*c*d-c^2*C₂))*cubic

#print axioms polar_division
#print axioms quartic_remainder
end ThreeCubesResearch.PrimeDirectionRunge
