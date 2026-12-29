import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Coefficients of degree-three numerators with quadratic denominator. -/
namespace ThreeCubesResearch.AGI.Quadratic
variable {K : Type*} [CommRing K]

def A (h d : K) := 6*h-2*d
def B (h d : K) := -d^2+12*h^2-6*h+3
def C (h d : K) := -6*d*h+8*h^3+12*h-2
def E (h d : K) := -2*d+3*h^2+3

theorem coeff (T h d : K) :
    (T^2+2*h*T+1)^3 - (T^3+d*T^2+3*h*T+1)^2 =
    T^2*(A h d*T^3+B h d*T^2+C h d*T+E h d) := by
  unfold A B C E
  ring

def F (h d : K) :=
  d^3+3*d^2-24*d*h^2-24*d*h+3*d+48*h^3+36*h^2-3

theorem disc (h d : K) :
    B h d^2-3*A h d*C h d = (d-3)*F h d := by
  unfold A B C F
  ring

theorem line (h : K) :
    27*A h 3^2*E h 3-B h 3^3 = -108*(h-1)^4*(4*h+5)^2 := by
  unfold A B E
  ring

def J (r : K) := 1+6*r^2-2*r^3
def H (r : K) := 2-6*r^2+5*r^3
def L (r : K) := 1+3*r-6*r^2+r^3
def I (r : K) := 1-3*r^2-2*r^3

theorem param (r k : K) :
    F (1+(2-r)*k) (3+6*k) = 4*k^2*(6*k*J r+27*r^2) := by
  unfold F J
  ring

theorem pair_param (r k : K) (hk : 6*k*J r+27*r^2=0) :
    3*(2*(1+(2-r)*k)*J r-H r)=0 ∧ (3+6*k)*J r=3*I r := by
  constructor
  · unfold H J at *
    linear_combination (2-r)*hk
  unfold I J at *
  linear_combination hk

theorem calcA (r : K) : 3*H r-6*I r=27*r^3 := by
  unfold H I
  ring

theorem calcB (r : K) :
    -9*I r^2+3*H r^2-3*H r*J r+3*J r^2 = 81*r^3*L r := by
  unfold H I J L
  ring

theorem calcE (r : K) :
    (-24*I r*J r+3*H r^2+12*J r^2)*J r^2 - 108*r^3*L r^3 =
    19683*r^6 := by
  unfold H I J L
  ring

def G (r u : K) := L r-9*r*u
def Hess (r u : K) := (u+1)*r^2+(2*u-1)*r+3*u^2-2*u+1
def Jac (r u : K) :=
  2*r^3*u+r^3+6*r^2*u^2-6*r*u^2+3*r*u-3*r-6*u^3+6*u^2-4*u+1

theorem den (r u : K) :
    G r u^2 - H r*G r u + J r^2 = 27*r^2*Hess r u := by
  unfold G L H J Hess
  ring

theorem num (r u : K) :
    2*G r u^3 - 6*I r*G r u^2 + 3*H r*J r*G r u - 2*J r^3 =
    243*r^3*Jac r u := by
  unfold G L H J I Jac
  ring

theorem hessian_identity (r u : K) :
    3*Jac r u^2+(1+4*u^3)*G r u^2=4*Hess r u^3 := by
  unfold G L Jac Hess
  ring

#print axioms coeff
#print axioms disc
#print axioms line
#print axioms param
#print axioms pair_param
#print axioms calcA
#print axioms calcB
#print axioms calcE
#print axioms den
#print axioms num
#print axioms hessian_identity
end ThreeCubesResearch.AGI.Quadratic
