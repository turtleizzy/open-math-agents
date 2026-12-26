import Dec26RSRotation

/-! Fixed-angle elimination and the two-square gap on the rotating conic. -/
namespace ThreeCubesResearch.RaySufficiency.Angle

variable {R : Type*} [CommRing R]

def P (n u : R) := n-u^3
def F (n u : R) := u^6-20*n*u^3-8*n^2
def K (n u : R) := u*(4*n-u^3)

theorem expressions {n u z T p r v : R}
    (hc : 3*T^2+4*(P n u)*z+u^4+8*n*u=0)
    (hr : p*r=3*u^2*z-u^3-2*n) (hv : p*v=T*(u-z)) :
    4*(P n u)*p*r=F n u-9*u^2*T^2 ∧
    4*(P n u)*p*v=3*T*(T^2+K n u) := by
  unfold P F K at *
  constructor
  · linear_combination 4*(n-u^3)*hr+3*u^2*hc
  · linear_combination 4*(n-u^3)*hv-T*hc

theorem cubic {n u T p r v m a b D : R}
    (hr : 4*(P n u)*p*r=F n u-9*u^2*T^2)
    (hv : 4*(P n u)*p*v=3*T*(T^2+K n u))
    (hm : a*r-3*b*v=D*m) (hp : p^2=m*P n u) :
    4*D*p^3=a*(F n u-9*u^2*T^2)-9*b*T*(T^2+K n u) := by
  linear_combination a*hr-3*b*hv-4*(P n u)*p*hm+4*D*p*hp

theorem eliminate {n u T h B t A a b D : R}
    (hc : 3*T^2=3*u^4-12*n*u-4*h^2*B^3*t)
    (hr : (3*a*u^2+3*b*T)*t=2*a*B+D*h*A^3) :
    (2*a*B+D*h*A^3-3*a*u^2*t)^2=
        3*b^2*t^2*(3*u^4-12*n*u-4*h^2*B^3*t) := by
  rw [←hr,←hc]
  ring

def G (n u T : R) := 6*T^3+3*u*(u^3+8*n)*T

theorem gap (n u T p : R) :
    4*(F n u-9*u^2*T^2)^2+3*(6*T*(T^2+K n u))^2-64*p^6-
      3*(G n u T)^2 =
      4*(F n u)^2-64*p^6+9*u^2*(u^3+8*n)^2*T^2 := by
  unfold F K G
  ring

theorem squareResidue {n u T p z r : R}
    (hc : 3*T^2+4*(P n u)*z+u^4+8*n*u=0)
    (hr : p*r=3*u^2*z-u^3-2*n) :
    (9*u^4*T)^2-81*n^3*(8*P n u-3*n)=
      (P n u)^2*(81*((P n u)^2-6*n^2)-72*u^6)-
        36*P n u*p*r*u^6 := by
  unfold P at *
  linear_combination 27*u^8*hc+36*(n-u^3)*u^6*hr

#print axioms expressions
#print axioms cubic
#print axioms eliminate
#print axioms gap
#print axioms squareResidue

end ThreeCubesResearch.RaySufficiency.Angle
