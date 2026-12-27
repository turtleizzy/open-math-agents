import Dec26RemCore

/-! When the level is a unit modulo three, choose the lifting polynomial
on the double root line at three. Both contracted forms then have integral
coefficients after division by 12 and 36. -/
namespace ThreeCubesResearch.CuspRem
namespace UnitLevel

section
variable {R : Type*} [CommRing R]

def Z (n L u v c t : R) : R :=
  -(L*c^2*n+6*L*c*v-c^2*n+4*c*n*u+2*c*v+3*n*v^2+
    t*(2*L*c^2+c^2+2*c*n*v-2*c*u+3*u^2)+t^2*(c*n*u-c*v+3*u*v))

def D (n L u v c t : R) : R :=
  2*L*c^3*n+6*L*c^2*n*u+36*L*c*u*v+2*c^3*n-6*c^2*n*u+12*c*n*u^2-
    6*c*n*v^2+12*c*u*v+18*n*u*v^2+
  t*(L^2*c^3-2*L*c^3+3*L*c^2*n*v+12*L*c^2*u+9*L*c*v^2-c^3-
    3*c^2*n*v+6*c^2*u+12*c*n*u*v-6*c*u^2+3*c*v^2+3*n*v^3+6*u^3)+
  t^2*(L*c^3*n+6*L*c^2*v+3*c^2*v+3*c*n*u^2+3*c*n*v^2-6*c*u*v+9*u^2*v)

variable {n L : R} (u v c t : R)

theorem second_scale (h : n^2=1+3*L) :
    second (4*n) (2*(3*u-c)) (n*c+3*v) c t= -12*Z n L u v c t := by
  unfold second Z
  linear_combination 4*c*(c*n+2*c*t+6*v)*h

theorem third_scale (h : n^2=1+3*L) :
    third (4*n) (2*(3*u-c)) (n*c+3*v) c t=36*D n L u v c t := by
  unfold third D
  linear_combination 4*c*(3*L*c^2*t+c^2*n^2*t+3*c^2*n*t^2+6*c^2*n-7*c^2*t+
    9*c*n*t*v+18*c*n*u+18*c*t^2*v+36*c*t*u+27*t*v^2+108*u*v)*h

end

#print axioms second_scale
#print axioms third_scale

end UnitLevel
end ThreeCubesResearch.CuspRem
