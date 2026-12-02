import MidpointSquarefreePencil

/-! The pencil of planes through a rational Fermat flex splits the
restricted sextic into a quadratic and a quartic. -/
namespace ThreeCubesResearch.MidpointFlexPlane
open MidpointPrimeDirections

theorem factors {K : Type*} [CommRing K] (b l x y z : K) (plane : b*(x+y)=l*z) :
    b*cubes x y z=z*(l*(x^2-x*y+y^2)+b*z^2) := by
  dsimp [cubes]
  linear_combination (x^2-x*y+y^2)*plane

theorem fixed_level {b l x y z n : ℤ} (plane : b*(x+y)=l*z) (level : cubes x y z=n) :
    z∣b*n := by
  rw [←level,factors b l x y z plane]
  exact dvd_mul_right _ _

theorem permutes_no_endpoints {a b c x y z h : ℤ} (hn : h≠0) (vn : a+b+c≠0) :
    x+y+z≠(x+h*a)+(y+h*b)+(z+h*c) := by
  intro eq
  apply mul_ne_zero hn vn
  linear_combination -eq

#print axioms factors
#print axioms fixed_level
#print axioms permutes_no_endpoints
end ThreeCubesResearch.MidpointFlexPlane
