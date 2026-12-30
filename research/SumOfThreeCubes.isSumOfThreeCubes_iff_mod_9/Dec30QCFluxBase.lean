import Dec29ICNThueOrder

/-! The rational small branch for the Fermat cubic in a moving plane. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

abbrev Poly := ℚ[X]

section Coordinates
variable {R : Type*} [CommRing R] (l m z u v : R)

def cubic : R :=
  4*(z*v-l*u)^3 + u*(u^2+3*(m*u+2*v)^2)

def slope : R :=
  -12*l*(z*v-l*u)^2 + 3*u^2+3*(m*u+2*v)^2+6*m*u*(m*u+2*v)

def discr : R :=
  (3*m^2+1)^2*z^6 + 24*l*m*(3*m^2+1)*z^5 + 24*l^2*(9*m^2+1)*z^4 +
  8*m*(36*l^3-m^2-3)*z^3 + 48*l*(3*l^3-m^2-1)*z^2 -
  96*l^2*m*z + 16*(1-4*l^3)

def con0 : R :=
  4*z^2*((3*m^2+1)*m*z^3 + 4*l*(4*m^2+1)*z^2 + 28*l^2*m*z + 16*l^3-4)

def con1 : R :=
  (3*m^2+1)^2*z^5 + 20*l*m*(3*m^2+1)*z^4 + 160*l^2*m^2*z^3 +
  4*m*(52*l^3+3*m^2-7)*z^2 + 16*l*(7*l^3+3*m^2-1)*z + 48*l^2*m

def con2 : R :=
  2*(2*l+m*z-z)*(2*l+m*z+z)*(3*m^2+1-4*l^3)

def coeff0 : R :=
  2*z*((3*m^2+1)^2*z^4 + 20*l*m*(3*m^2+1)*z^3 +
    4*l^2*(37*m^2+3)*z^2 + 16*m*(10*l^3-1)*z + 16*l*(4*l^3-1))

theorem plane (x y w : R) (hz : z*v=x+l*u) (hs : u=y+w)
    (hk : y-w=2*v+m*u) :
    cubic l m z u v=4*(x^3+y^3+w^3) := by
  unfold cubic
  rw [hz,show m*u+2*v = y-w by linear_combination -hk,hs]
  ring

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3200000 in
theorem connection :
    12*discr l m z*v^2*(z*v-l*u)^2 +
        slope l m z u v*(con0 l m z*v^2+con1 l m z*u*v+con2 l m z*u^2) =
      (3*con2 l m z*u+(coeff0 l m z+con1 l m z)*v)*cubic l m z u v := by
  unfold cubic slope con0 con1 con2 coeff0 discr
  ring

end Coordinates

def E (l m : ℚ) (P Q : Poly) := cubic (C l) (C m) X P Q
def A (l m : ℚ) (P Q : Poly) := slope (C l) (C m) X P Q
def D (l m : ℚ) : Poly := discr (C l) (C m) X
def U (l m : ℚ) : Poly := con0 (C l) (C m) X
def V (l m : ℚ) : Poly := con1 (C l) (C m) X
def W (l m : ℚ) : Poly := con2 (C l) (C m) X
def B (l m : ℚ) : Poly := coeff0 (C l) (C m) X

def det (l m : ℚ) (P Q : Poly) :=
  D l m*(derivative P*Q-P*derivative Q) - U l m*Q^2 - V l m*P*Q - W l m*P^2

theorem deriv (l m : ℚ) (P Q : Poly) :
    Q*derivative (E l m P Q) - 3*derivative Q*E l m P Q =
      12*Q*(X*Q-C l*P)^2*Q + A l m P Q*(derivative P*Q-P*derivative Q) := by
  unfold E A cubic slope
  simp only [derivative_add,derivative_mul,derivative_sub,derivative_pow,derivative_C,
    derivative_X,derivative_ofNat,map_natCast]
  norm_num
  ring

theorem wronskian (l m : ℚ) (P Q : Poly) :
    D l m*Q*derivative (E l m P Q) -
      (3*D l m*derivative Q+3*W l m*P+(B l m+V l m)*Q)*E l m P Q =
    A l m P Q*det l m P Q := by
  have h : 12*D l m*Q^2*(X*Q-C l*P)^2 +
        A l m P Q*(U l m*Q^2+V l m*P*Q+W l m*P^2) =
      (3*W l m*P+(B l m+V l m)*Q)*E l m P Q :=
    connection (C l) (C m) X P Q
  unfold det
  linear_combination D l m * deriv l m P Q + h

#print axioms plane
#print axioms connection
#print axioms wronskian

end
end Flux

end ThreeCubesResearch.QC
