import Mathlib

/-! Three collinear denominators from a cubic over the Eisenstein rationals. -/
namespace ThreeCubesResearch.ID.Orbit

variable {R : Type} [CommRing R]

def D (n a b c e f : R) := n*b^2+8*(e*a+f*c)
def H (n a b c e f : R) :=
  -n^2*b^3-12*n*b*(e*a+f*c)-32*n*c^3-24*e^2*f-8*f^3
def U (n b c e f : R) := 4*(e^2-f^2-n*c*b)
def V (n a b c e f : R) :=
  -8*e^3-24*e*f^2+12*n*e*c*b-4*n*a*(a^2-9*c^2)

set_option maxHeartbeats 1200000 in
theorem identity {n a b c e f : R} (hb : a^2=b*f+c^2) :
    n*D n a b c e f^3-H n a b c e f^2 =
    U n b c e f^3-V n a b c e f^2 := by
  unfold D H U V
  linear_combination
    16*n*(a^4*n + a^2*b*f*n - 17*a^2*c^2*n - 6*a*b*c*e*n +
      36*a*e^3 + 12*a*e*f^2 + 3*b^2*e^2*n + b^2*f^2*n -
      16*b*c^2*f*n + 64*c^4*n + 96*c*e^2*f)*hb

/-- Linear sections in the sum and the third cube. -/
theorem linear {u v r : R} (h : 2*v=6*r*u-9*r^3) :
    4*(u^3-v^2)=4*(u-3*r^2)^3+27*r^6 := by
  linear_combination -(2*v+6*r*u-9*r^3)*h

/-- Chebyshev cubic with a rational root. -/
theorem root {u v r w : R} (h : v=4*w^3-3*u*w)
    (hw : 2*w*(u-4*w^2)=3*r^3) :
    4*(u^3-v^2)=4*(u-4*w^2)^3+27*r^6 := by
  linear_combination -4*(v+4*w^3-3*u*w)*h + 3*(2*w*(u-4*w^2)+3*r^3)*hw

#print axioms identity
#print axioms linear
#print axioms root

end ThreeCubesResearch.ID.Orbit
