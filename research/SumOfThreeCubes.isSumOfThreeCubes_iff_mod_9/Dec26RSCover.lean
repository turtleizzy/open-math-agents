import Dec26RSAngle

/-! The quartic and its companion curve. Field arguments and existence of the
Pell orbits are separate. -/
namespace ThreeCubesResearch.RaySufficiency.Cover

open Angle
variable {R : Type*} [CommRing R]

def W (n z u : R) := -u^4+4*z*u^3-8*n*u-4*n*z
def H (n z u : R) := 4*n^2-4*n*u^3+8*n*u*z^2+u^4*z^2
def L (t u : R) := u^2-2*t*u-2*t^2
def E (n z X : R) := X^3-27*n*z*X-27*n*(n+z^3)

theorem norm (n z u : R) :
    (L z u)^2+W n z u = -4*(n-z^3)*(2*u+z) := by
  unfold W L
  ring

theorem factor (t z u : R) :
    H (t^3) z u-(t^2+z*t)*W (t^3) z u=(t^2+z*t+z^2)*(L t u)^2 := by
  unfold H W L
  ring

theorem jacobian (n z u : R) :
    (H n z u)^3-3*n*z*(H n z u)*(W n z u)^2-n*(n+z^3)*(W n z u)^3 =
    (n-z^3)^2*(F n u)^2 := by
  unfold H W F
  ring

theorem total (n z c : R) :
    (3*(n-c*z^2))^3-27*n*z*(3*(n-c*z^2))*(c-z)^2-
      27*n*(n+z^3)*(c-z)^3=27*(n-z^3)^2*(n-c^3) := by ring

theorem actual (x y z : R) :
    E (x^3+y^3+z^3) z (3*(x^2-x*y+y^2-z^2)) =
      -81*(x^2-x*y+y^2)^2*(x+z)*(y+z) := by
  unfold E
  ring

theorem exact {n z S q k v : R}
    (hs : n-S^3=3*(S-z)*k*q^2) (hv : v^2=(S+z)^2+4*k*q^2) :
    (S-z)^3+3*(S-z)*v^2+4*z^3=4*n := by
  linear_combination 3*(S-z)*hv-4*hs

theorem twoAbscissas (n z a b : R) :
    3*(n-a*z^2)*(b-z)-3*(n-b*z^2)*(a-z)=
      3*(b-a)*(n-z^3) := by ring

theorem pellCurve {a b : ℤ} (h : a^2-3*b^2=1) :
    (-486*(45*b^3+12*b-2*a*(12*b^2+1)))^2=
    E 108 (-9*b^2) (108*(6*b^2+1-3*a*b)) := by
  unfold E
  linear_combination 944784*(36*a*b^3-72*b^4-12*b^2+1)*h

theorem pellPair {a b : ℤ} (h : a^2-3*b^2=1) :
    43^2*4*(108-(-9*b^2)^3)=36*((99*b^2+72*a*(3*b^2-2))^2+
      3*(216*b^2-11*a*(3*b^2-2))^2) ∧
    4*(108-(-9*b^2)^3)=36*((9*b^3)^2+3*(-2)^2) := by
  constructor
  · linear_combination -199692*(3*b^2-2)^2*h
  · ring

#print axioms norm
#print axioms factor
#print axioms jacobian
#print axioms total
#print axioms actual
#print axioms exact
#print axioms twoAbscissas
#print axioms pellCurve
#print axioms pellPair

end ThreeCubesResearch.RaySufficiency.Cover
