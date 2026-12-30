import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Nondegenerate second contact in the rational plane argument. -/

namespace ThreeCubesResearch.FX.Plane
variable {R : Type*} [CommRing R] {x y z a b c u v w : R}

def normal (x y a b : R) : R := x^2*y*b-y^2*x*a

def hess (x y z u v w : R) : R := x*u^2+y*v^2+z*w^2

theorem gram (x y z a b c : R) :
    hess x y z (normal y z b c) (normal z x c a) (normal x y a b) =
      x*y*z*((x^3+y^3+z^3)*hess x y z a b c-(x^2*a+y^2*b+z^2*c)^2) := by
  unfold hess normal
  ring

theorem first_axis
    (h : x^2*u+y^2*v+z^2*w = 0)
    (t : x*a*u+y*b*v+z*c*w = 0) :
    u^2*hess x y z (normal y z b c) (normal z x c a) (normal x y a b) =
    normal y z b c ^ 2*hess x y z u v w := by
  have f : u*normal z x c a=v*normal y z b c := by
    unfold normal
    linear_combination z^2*t-z*c*h
  have g : u*normal x y a b=w*normal y z b c := by
    unfold normal
    linear_combination y*b*h-y^2*t
  unfold hess
  linear_combination y*(u*normal z x c a+v*normal y z b c)*f +
    z*(u*normal x y a b+w*normal y z b c)*g

theorem regular [IsDomain R]
    (hx : x*y*z ≠ 0) (hn : x^3+y^3+z^3 ≠ 0)
    (hr : x^2*a+y^2*b+z^2*c = 0) (hh : hess x y z a b c ≠ 0)
    (h : x^2*u+y^2*v+z^2*w = 0) (t : x*a*u+y*b*v+z*c*w = 0)
    (hu : u ≠ 0) : hess x y z u v w ≠ 0 := by
  intro he
  have eq := first_axis h t
  rw [gram,hr,zero_pow (by decide : 2 ≠ 0),sub_zero,he,mul_zero] at eq
  exact mul_ne_zero (pow_ne_zero 2 hu) (mul_ne_zero hx (mul_ne_zero hn hh)) eq

theorem coordinate_line [IsDomain R] (hx : x*y ≠ 0) (hn : x^3+y^3 ≠ 0)
    (h : x^2*u+y^2*v=0) (hu : u ≠ 0) : x*u^2+y*v^2 ≠ 0 := by
  intro he
  apply mul_ne_zero (mul_ne_zero hx hn) (pow_ne_zero 2 hu)
  linear_combination y*(x^2*u-y^2*v)*h+y^4*he

theorem exceptional (x y r : R) (h : x^2+r*y^2=0) (k : x+r^2*y=0) :
    (r^4+r)*y^2=0 := by
  linear_combination h-(x-r^2*y)*k

theorem contact (x y z u v w : R)
    (h : (x+u)^3+(y+v)^3+(z+w)^3=x^3+y^3+z^3) :
    3*(x^2*u+y^2*v+z^2*w)= -3*hess x y z u v w-(u^3+v^3+w^3) := by
  unfold hess
  linear_combination h

#print axioms gram
#print axioms first_axis
#print axioms regular
#print axioms coordinate_line
#print axioms exceptional
#print axioms contact
end ThreeCubesResearch.FX.Plane
