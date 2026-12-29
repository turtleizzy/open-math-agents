import Mathlib

/-! A fifth power identity from three mixed moments, valid with torsion and a common multiplier. -/
namespace ThreeCubesResearch.Block

variable {R : Type} [CommRing R] {a b c x y z l : R}

theorem triple (g : l*(x*a^2+y*b^2+z*c^2)=0) (h : l*(a*x^2+b*y^2+c*z^2)=0)
    (f : l*(x^3+y^3+z^3)=0) :
    l*(a^3+b^3+c^3)*x*y*z=0 := by
  linear_combination (a*y*z+b*x*z+c*x*y)*g-(a*b*z+a*c*y+b*c*x)*h+a*b*c*f

theorem pair (g : l*(x*a^2+y*b^2+z*c^2)=0) (h : l*(a*x^2+b*y^2+c*z^2)=0)
    (f : l*(x^3+y^3+z^3)=0) :
    l*(a^3+b^3+c^3)*(b^3+c^3)*(y*z)^2=0 := by
  have d : l*(b^3+c^3)*y*z= l*x*(a*b*c*x-a^2*(b*z+c*y)) := by
    linear_combination (b*z+c*y)*g-b*c*h
  linear_combination (a^3+b^3+c^3)*y*z*d+(a*b*c*x-a^2*(b*z+c*y))*triple g h f

theorem fifth (g : l*(x*a^2+y*b^2+z*c^2)=0) (h : l*(a*x^2+b*y^2+c*z^2)=0)
    (f : l*(x^3+y^3+z^3)=0) :
    l*((a^3+b^3+c^3)*(c^3+a^3)*(a^3+b^3))*x^5=0 := by
  have v := pair (a:=b) (b:=c) (c:=a) (x:=y) (y:=z) (z:=x)
    (l:=l) (by linear_combination g) (by linear_combination h) (by linear_combination f)
  have w := pair (a:=c) (b:=a) (c:=b) (x:=z) (y:=x) (z:=y)
    (l:=l) (by linear_combination g) (by linear_combination h) (by linear_combination f)
  linear_combination ((a^3+b^3+c^3)*(c^3+a^3)*(a^3+b^3))*x^2*f-
    (a^3+b^3)*z*v-(c^3+a^3)*y*w

#print axioms triple
#print axioms pair
#print axioms fifth

end ThreeCubesResearch.Block
