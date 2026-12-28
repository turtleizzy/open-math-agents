import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The Laurent determinant of two tangent vectors on a diagonal cubic. -/
namespace ThreeCubesResearch.Pole

variable {K : Type*} [CommRing K]

theorem cross_one {x y z a b c d e f : K}
    (unitF : x^3 + y^3 + z^3 = 1)
    (v : x^2*a + y^2*b + z^2*c = 0)
    (w : x^2*d + y^2*e + z^2*f = 0) :
    b*f-c*e = (x*(b*f-c*e)+y*(c*d-a*f)+z*(a*e-b*d))*x^2 := by
  linear_combination -(b*f-c*e)*unitF + (y*f-z*e)*v + (z*b-y*c)*w

theorem cross {x y z a b c d e f : K}
    (unitF : x^3 + y^3 + z^3 = 1)
    (v : x^2*a + y^2*b + z^2*c = 0)
    (w : x^2*d + y^2*e + z^2*f = 0) :
    ∃ h : K, b*f-c*e=h*x^2 ∧ c*d-a*f=h*y^2 ∧ a*e-b*d=h*z^2 := by
  refine ⟨_,cross_one unitF v w,?_,?_⟩
  · have r := cross_one (x:=y) (y:=z) (z:=x) (a:=b) (b:=c) (c:=a) (d:=e) (e:=f) (f:=d)
      (by linear_combination unitF) (by linear_combination v) (by linear_combination w)
    linear_combination r
  · have r := cross_one (x:=z) (y:=x) (z:=y) (a:=c) (b:=a) (c:=b) (d:=f) (e:=d) (f:=e)
      (by linear_combination unitF) (by linear_combination v) (by linear_combination w)
    linear_combination r

end ThreeCubesResearch.Pole
