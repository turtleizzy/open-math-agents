import Mathlib

/-! The homogeneous resultant of the three direction polars at an
old source. The minor identity works over rings with zero divisors. -/
namespace ThreeCubesResearch.FixedSourcePolarResultant
variable {R : Type*} [CommRing R]

def obstruction (a b c : R) :=
  (a^3+b^3+c^3)^2*(a^3+b^3)*(a^3+c^3)*(b^3+c^3)

private def res (A B C D E F G : R) :=
  A^3*G^2-A^2*B*F*G-2*A^2*C*E*G+A^2*C*F^2+A*B^2*E*G+3*A*B*C*D*G
  -A*B*C*E*F-2*A*C^2*D*F+A*C^2*E^2-B^3*D*G+B^2*C*D*F-B*C^2*D*E+C^3*D^2

private theorem minor (A B C D E F G y z : R)
    (g : A*y^2+B*y*z+C*z^2=0) (h : D*y^3+E*y^2*z+F*y*z^2+G*z^3=0) :
    res A B C D E F G*z^4=0 := by
  unfold res
  linear_combination
    ((A^2*D*F-A*B*D*E-A*C*D^2+B^2*D^2)*y^2
    +(-A^2*D*G+A^2*E*F-A*B*E^2+B^2*D*E-B*C*D^2)*y*z
    +(-A^2*E*G+A^2*F^2+A*B*D*G-A*B*E*F-2*A*C*D*F+A*C*E^2
      +B^2*D*F-B*C*D*E+C^2*D^2)*z^2)*g
    +((-A^3*F+A^2*B*E+A^2*C*D-A*B^2*D)*y
    +(A^3*G-A^2*B*F-A^2*C*E+A*B^2*E+2*A*B*C*D-B^3*D)*z)*h

theorem determinant (a b c : R) :
    res (b*(a^3+b^3)) (2*b^2*c^2) (c*(a^3+c^3)) (a^6-b^6)
      (-3*b^4*c^2) (-3*b^2*c^4) (a^6-c^6)=a^9*obstruction a b c := by
  unfold res obstruction
  ring

theorem annihilates (a b c x y z : R)
    (linear : a^2*x+b^2*y+c^2*z=0) (quadratic : a*x^2+b*y^2+c*z^2=0)
    (cubic : x^3+y^3+z^3=0) : a^9*obstruction a b c*z^4=0 := by
  have l : b^2*y+c^2*z= -(a^2*x) := by linear_combination linear
  have g : b*(a^3+b^3)*y^2+(2*b^2*c^2)*y*z+c*(a^3+c^3)*z^2=0 := by
    calc _ = (b^2*y+c^2*z)^2+a^3*(b*y^2+c*z^2) := by ring
         _ = 0 := by rw [l];linear_combination a^3*quadratic
  have h : (a^6-b^6)*y^3+(-3*b^4*c^2)*y^2*z+(-3*b^2*c^4)*y*z^2+(a^6-c^6)*z^3=0 := by
    calc _ = -(b^2*y+c^2*z)^3+a^6*(y^3+z^3) := by ring
         _ = 0 := by rw [l];linear_combination a^6*cubic
  have result := minor _ _ _ _ _ _ _ y z g h
  rwa [determinant] at result

theorem at_units {a b c x y z : R} (ua : IsUnit a) (uz : IsUnit z)
    (linear : a^2*x+b^2*y+c^2*z=0) (quadratic : a*x^2+b*y^2+c*z^2=0)
    (cubic : x^3+y^3+z^3=0) : obstruction a b c=0 := by
  have eq := annihilates a b c x y z linear quadratic cubic
  obtain ⟨u,hu⟩ := (ua.pow 9).mul (uz.pow 4)
  have zero : (u:R)*obstruction a b c=0 := by rw [hu];linear_combination eq
  simpa [←mul_assoc] using congrArg (fun t:R => (↑u⁻¹:R)*t) zero

#print axioms determinant
#print axioms annihilates
#print axioms at_units
end ThreeCubesResearch.FixedSourcePolarResultant
