import Dec29FXPlaneHessian
import Mathlib.Algebra.Ring.Divisibility.Basic

/-! Recovery of the near-double direction using only the coefficients at the
    beginning of a constant projection interval. -/

namespace ThreeCubesResearch.FX.Plane
variable {R : Type*} [CommRing R] {l b c d t q : R}

def value (l b c d t : R) := l*t^3+b*t^2+c*t+d
def slope (l b c t : R) := 3*l*t^2+2*b*t+c
def numer (l b c d : R) := 9*l*d-b*c
def denom (l b c : R) := 2*(b^2-3*l*c)

theorem translate (l b c d t : R) :
    numer l (b+3*l*t) (slope l b c t) (value l b c d t) =
      numer l b c d - denom l b c*t ∧
    denom l (b+3*l*t) (slope l b c t) = denom l b c := by
  unfold numer denom slope value
  constructor <;> ring

theorem recover (h : q ∣ value l b c d t) (h' : q ∣ slope l b c t) :
    q ∣ numer l b c d - denom l b c*t ∧
    q ∣ denom l b c-2*(b+3*l*t)^2 := by
  constructor
  · rw [←(translate l b c d t).1]
    exact dvd_sub (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right h' _)
  · rw [←(translate l b c d t).2,denom]
    rw [show 2*((b+3*l*t)^2-3*l*slope l b c t)-2*(b+3*l*t)^2 =
        -(6*l)*slope l b c t by ring]
    exact dvd_mul_of_dvd_right h' _

theorem square_recovery (h : q ∣ value l b c d t) (h' : q ∣ slope l b c t)
    (x r : R) :
    q ∣ (denom l b c*x+numer l b c d*r)^2-denom l b c^2*(x+t*r)^2 := by
  rw [←mul_pow,sq_sub_sq]
  apply dvd_mul_of_dvd_right
  rw [show denom l b c*x+numer l b c d*r-denom l b c*(x+t*r)=
    (numer l b c d-denom l b c*t)*r by ring]
  exact dvd_mul_of_dvd_left (recover h h').1 _

theorem line_value (x y z a b c n t : R) :
    value (a^3+b^3+c^3) (3*hess x y z a b c) (3*(x^2*a+y^2*b+z^2*c))
      (x^3+y^3+z^3-n) t = (x+t*a)^3+(y+t*b)^3+(z+t*c)^3-n := by
  unfold value hess
  ring

theorem line_slope (x y z a b c t : R) :
    slope (a^3+b^3+c^3) (3*hess x y z a b c) (3*(x^2*a+y^2*b+z^2*c)) t =
    3*((x+t*a)^2*a+(y+t*b)^2*b+(z+t*c)^2*c) := by
  unfold slope hess
  ring

theorem exact_root {K : Type*} [Field K] {l b c d t : K}
    (h : value l b c d t = 0) (h' : slope l b c t=0)
    (hd : denom l b c ≠ 0) : numer l b c d/denom l b c=t := by
  have ht := (translate l b c d t).1
  rw [h,h',numer] at ht
  rw [div_eq_iff hd, mul_comm]
  linear_combination -ht

#print axioms translate
#print axioms recover
#print axioms square_recovery
#print axioms line_value
#print axioms line_slope
#print axioms exact_root
end ThreeCubesResearch.FX.Plane
