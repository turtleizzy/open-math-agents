import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Algebraic identities for an Eisenstein-norm pencil. -/
namespace ThreeCubesResearch.AGI.Pencil
variable {K : Type*} [CommRing K]

def D (T l : K) := T * (1+T)^2 * l^2

def H (T l : K) := 27 + T^2*l^2*(9+D T l)^2

def Z (T l : K) := 27*(1+8*T) + T^2*l^2*(15+6*T+D T l)^2

def U (T l : K) := 27*(8*T^2+20*T-1) + T^2*l^2 *
  (27*(4*T^2+14*T+13)+18*(T+2)*D T l+(D T l)^2)

def V (T l : K) := 6*T*l*(9*(T+2)+D T l)

def W (T l J : K) := U T l + J * V T l

def P (T : K) := T*(1+T)

def b (T : K) := 3*T*(5+2*T)

def norm (T r s t : K) := r^3+T*s^3+T^2*t^3-3*T*r*s*t

set_option maxHeartbeats 4000000 in
theorem identity (T l : K) : Z T l ^3 - H T l * (U T l ^2+3*V T l ^2) =
    108^3*T*(1-T)^3 := by
  unfold Z H U V D
  ring

/-- The specialization where the denominator of z degenerates. -/
theorem split (l : K) : Z 1 l = (l^2+3)*(4*l^2+3)*(4*l^2+27) := by
  unfold Z D
  ring

/-- The second factor is also a cubic norm up to a cubic norm. -/
theorem normP (T : K) : norm T 0 1 1 = P T := by
  unfold norm P
  ring

set_option maxHeartbeats 1000000 in
theorem normW {J : K} (hj : J^2 = -3) (T l : K) :
    let R := P T * l
    let r := R^2+b T-6*T
    norm T r (J*R-3*T) (J*R-3) = P T ^2 * W T l J := by
  intro R r
  unfold norm W U V D
  dsimp [r,R,b,P]
  linear_combination ((T*(1+T) * J * (T*(1+T) * l)^3) -
    (18*T^2+3*T*((T*(1+T)*l)^2+3*T*(5+2*T)-6*T))*(T*(1+T)*l)^2) * hj

/-- Integral rows can be obtained whenever the displayed scalings have integral values. -/
theorem row {n t l z h a c x y : K} [IsDomain K]
    (hd : 108*t*(1-n*t^3) ≠ 0)
    (hz : (108*t*(1-n*t^3))*z = Z (n*t^3) l)
    (hh : (108*t*(1-n*t^3))^3*(a^2+3*c^2)*h = -H (n*t^3) l)
    (hx : x = -(a*U (n*t^3) l-3*c*V (n*t^3) l + a*V (n*t^3) l+c*U (n*t^3) l))
    (hy : y = -2*(a*V (n*t^3) l+c*U (n*t^3) l)) :
    n = z^3+h*(x^2-x*y+y^2) := by
  rw [hx,hy]
  apply mul_left_cancel₀ (pow_ne_zero 3 hd)
  have he := congrArg (fun k : K => k^3) hz
  linear_combination -identity (n*t^3) l - he -
    (U (n*t^3) l ^2+3*V (n*t^3) l ^2) * hh

#print axioms identity
#print axioms split
#print axioms normP
#print axioms normW
#print axioms row
end ThreeCubesResearch.AGI.Pencil
