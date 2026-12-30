import Dec30QCFluxRank

/-! Two algebraic differential rows from one branch and one scalar square root. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

section Coordinates
variable {R : Type*} [CommRing R] (l m z u : R)

def vecP : R := 12*(m+l^2*z)+3*(3*m^2+1-4*l^3)*u
def vecQ : R := 24*(1-l*z^2)+36*(m+l^2*z)*u+3*(3*m^2+1-4*l^3)*u^2
def fieldY : R := con0 l m z + con1 l m z*u + con2 l m z*u^2

theorem matrix_det :
    vecQ l m z u + u*vecP l m z u = 2*slope l m z u 1 := by
  unfold vecP vecQ slope
  ring

set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

theorem deriv_slope :
    24*(l^2*u-l*z)*discr l m z + 2*vecP l m z u*fieldY l m z u =
    (coeff0 l m z+con2 l m z*u)*slope l m z u 1 + 3*con2 l m z*cubic l m z u 1 := by
  unfold discr vecP fieldY slope coeff0 cubic con0 con1 con2
  ring

theorem deriv_vecP :
    12*l^2*discr l m z + 3*(3*m^2+1-4*l^3)*fieldY l m z u =
    (coeff0 l m z-con1 l m z)*vecP l m z u + con2 l m z*vecQ l m z u := by
  unfold discr vecP vecQ fieldY coeff0 con0 con1 con2
  ring

theorem deriv_vecQ :
    (36*l^2*u-48*l*z)*discr l m z +
    (36*(m+l^2*z)+6*(3*m^2+1-4*l^3)*u)*fieldY l m z u =
    coeff0 l m z*vecQ l m z u - con0 l m z*vecP l m z u + 6*con2 l m z*cubic l m z u 1 := by
  unfold discr vecP vecQ fieldY coeff0 cubic con0 con1 con2
  ring

end Coordinates

theorem trace (l m : ℚ) : derivative (D l m) = 2*(2*B l m - V l m) := by
  unfold D B V discr coeff0 con1
  simp only [derivative_add,derivative_sub,derivative_mul,derivative_pow,derivative_C,
    derivative_X,derivative_ofNat,map_natCast]
  norm_num
  ring

#print axioms matrix_det
#print axioms deriv_slope
#print axioms deriv_vecP
#print axioms deriv_vecQ
#print axioms trace

end
end Flux

end ThreeCubesResearch.QC
