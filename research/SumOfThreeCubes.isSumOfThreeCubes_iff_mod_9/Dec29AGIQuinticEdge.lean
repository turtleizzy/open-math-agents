import Dec29AGIQuintic
import Mathlib.Data.ZMod.Basic

/-! Coefficient and residue calculations in Dec29AGIQuinticEdge.md. -/

namespace ThreeCubesResearch.AGI.Quintic.Edge

set_option maxHeartbeats 1700000

variable {R : Type*} [CommRing R]

theorem rescaleNorm (a b c k t : R) :
    N (a*k) (b*k) (c*k) t = k^3*N a b c t := by
  unfold N
  ring

theorem cancelNorm (t s d z a : R) (h : 4*(t*d^3-(t*z)^3) = t*s*(12*a^2+s^2*t^2)) :
    4*t * (N d 0 (-z) t) = t * s * (12*a^2+s^2*t^2) := by
  rw [← h]
  unfold N
  ring

theorem wildQuadratic (a d e y : R) :
    (a*y)^2*(d+e*y)-(d+e*y)^3 =
    -d^3 - 3*d^2*e*y + (a^2*d - 3*d*e^2)*y^2 + (a^2*e-e^3)*y^3 := by
  ring

theorem tameQuadratic (a d e f y : R) :
    (a*y)^2*d-(e+f*y)^3 =
    -e^3 - 3*e^2*f*y + (a^2*d - 3*e*f^2)*y^2 - f^3*y^3 := by
  ring

theorem quadraticNonzero :
    ∀ a d u : ZMod 3, a ≠ 0 → d ≠ 0 → a^2*d - 3*u ≠ 0 := by
  decide

theorem markT (a b c d e f k : R) :
    T (3*a) (3*b) (3*c) (3*d) e f (3*k) =
    -3*k*(e^3+3*k*f^3) +
    27*(a^2*d-d^3+k*(b^2*e-a*b*f-a*c*e+d*e*f-3*b*c*d)+3*k^2*c^2*f) := by
  unfold T
  ring

theorem markW0 (a b c d e f k : R) :
    W0 (3*a) (3*b) (3*c) (3*d) e f (3*k) =
    9*(a^2+2*k*e*f)+27*(d^2+2*k*b*c) := by
  unfold W0
  ring

theorem markW1 (a b c d e f k : R) :
    W1 (3*a) (3*b) (3*c) (3*d) e f (3*k) =
    9*(2*a*b+2*d*e+k*f^2)+27*k*c^2 := by
  unfold W1
  ring

theorem markW2 (a b c d e f k : R) :
    W2 (3*a) (3*b) (3*c) (3*d) e f (3*k) =
    3*e^2+9*(b^2+2*a*c+2*d*f) := by
  unfold W2
  ring

theorem liftCube (e j : R) :
    (e+3*j)^3 = e^3 + 9*(e^2*j+3*e*j^2+3*j^3) := by ring

theorem residueMark :
    ∀ e k f : ZMod 3, e ≠ 0 → e^3 + 2*k*f^3 = 0 → k*e*f=1 ∧ f≠0 := by
  decide

theorem residueA :
    ∀ a : ZMod 3, a^2+2 ≠ 0 → a=0 := by
  decide

theorem residueD :
    ∀ d e k f : ZMod 3, k ≠ 0 → f ≠ 0 → 2*d*e+k*f^2=0 → d ≠ 0 := by
  decide

theorem topW1 (a b c d e r y : R) :
    W1 (a*y) (b*y) (c*y) (d*y) (e*y) 0 (3*y) -
      r * W0 (a*y) (b*y) (c*y) (d*y) (e*y) 0 (3*y) =
    (2*a*b+6*d*e-r*(a^2+3*d^2))*y^2 + 3*c*(c-2*r*b)*y^3 := by
  unfold W1 W0
  ring

theorem topW0 (a b d e r y : R) :
    W0 (a*y) (b*y) (2*r*b*y) (d*y) (e*y) 0 (3*y) -
      r*(3*y)*W2 (a*y) (b*y) (2*r*b*y) (d*y) (e*y) 0 (3*y) =
    (a^2+3*d^2)*y^2 + 3*r*(3*(b^2-e^2)-4*r*a*b)*y^3 := by
  unfold W0 W2
  ring

#print axioms rescaleNorm
#print axioms cancelNorm
#print axioms wildQuadratic
#print axioms tameQuadratic
#print axioms quadraticNonzero
#print axioms markT
#print axioms markW0
#print axioms markW1
#print axioms markW2
#print axioms liftCube
#print axioms residueMark
#print axioms residueA
#print axioms residueD
#print axioms topW1
#print axioms topW0

end ThreeCubesResearch.AGI.Quintic.Edge

namespace ThreeCubesResearch.AGI.Quintic.Edge

set_option maxHeartbeats 3100000

theorem residueScale :
    ∀ e k f r : ZMod 3, e^3 + 2*k*f^3 - k*r^3*e^3 = 0 → k*(f+r*e)=e := by
  decide

theorem residueScaleA :
    ∀ e k f r : ZMod 3, e≠0 → k*(f+r*e)=e → 2*k*e*f-r*k*e^2=2 := by
  decide

theorem residueScaleD :
    ∀ e k f r d : ZMod 3, e≠0 → k*(f+r*e)=e →
      2*d*e + k*f^2 - 2*r*k*e*f=0 → d=f := by
  decide

theorem residueScaleSlope :
    ∀ e k f r : ZMod 3, e≠0 → k*(f+r*e)=e → k*f+r^2*e+r*f=e := by
  decide

theorem residueLaurentD :
    ∀ e k f q d : ZMod 3, k*e*f=1 → 2*d*e+k*f^2+q*e^2=0 → d=(k+q)*e := by
  decide

theorem residueLaurentSlope :
    ∀ a k q e : ZMod 3, a≠0 → k≠0 → e≠0 → a*((k+q)*e) ≠ q*a*e := by
  decide

theorem laurentShift {R : Type*} [CommRing R] (c g k z : R) :
    c*(k+z)+g=(c*k+g)+c*z := by ring

theorem poleFactor {R : Type*} [CommRing R] (a d q c w : R) :
    3*(c^2+3*(w*c)^2)+3*q*(2*a*c+6*d*(w*c)) =
    3*c*((1+3*w^2)*c+2*q*a+6*q*d*w) := by ring

#print axioms residueScale
#print axioms residueScaleA
#print axioms residueScaleD
#print axioms residueScaleSlope
#print axioms residueLaurentD
#print axioms residueLaurentSlope
#print axioms laurentShift
#print axioms poleFactor

end ThreeCubesResearch.AGI.Quintic.Edge
