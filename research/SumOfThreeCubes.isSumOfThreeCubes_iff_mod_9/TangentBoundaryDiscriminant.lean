import QuarticTangentSquareLattice

/-! Discriminant of the cubic of directions on the Fermat boundary in a
coordinate chart of the tangent plane, and its full binary basis change. -/
namespace ThreeCubesResearch.TangentBoundaryDiscriminant
open QuarticTangentSquareLattice
variable {R : Type*} [CommRing R]

def atDirection (a b c d u v : R) := a*u^3+b*u^2*v+c*u*v^2+d*v^3

theorem tangent_eval (x y z s t : R) :
    (-y^2*s-z^2*t)^3+(x^2*s)^3+(x^2*t)^3 =
      atDirection (x^6-y^6) (-3*y^4*z^2) (-3*y^2*z^4) (x^6-z^6) s t := by
  unfold atDirection
  ring

theorem tangent_disc (x y z : R) :
    disc (x^6-y^6) (-3*y^4*z^2) (-3*y^2*z^4) (x^6-z^6) =
      27*x^12*(x^3+y^3+z^3)*(-x^3+y^3+z^3)*(x^3-y^3+z^3)*(x^3+y^3-z^3) := by
  unfold disc
  ring

set_option maxHeartbeats 1600000 in
/-- After replacing (u,v) by (i*u+j*v,k*u+l*v), the four coefficients
are the cubic along each basis vector and the two mixed values. -/
theorem change_basis (a b c d i j k l : R) :
    disc (atDirection a b c d i k)
      (3*a*i^2*j+b*(i^2*l+2*i*j*k)+c*(2*i*k*l+j*k^2)+3*d*k^2*l)
      (3*a*i*j^2+b*(2*i*j*l+j^2*k)+c*(i*l^2+2*j*k*l)+3*d*k*l^2)
      (atDirection a b c d j l) = (i*l-j*k)^6 * disc a b c d := by
  unfold disc atDirection
  ring

#print axioms tangent_eval
#print axioms tangent_disc
#print axioms change_basis
end ThreeCubesResearch.TangentBoundaryDiscriminant
