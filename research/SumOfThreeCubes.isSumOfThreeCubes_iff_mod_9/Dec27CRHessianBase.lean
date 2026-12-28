import Mathlib.Tactic

/-! A rational cubic identity from the Hessian of
    U X³ + 3 T X² − 3 H X + n U. -/
namespace ThreeCubesResearch.CRHessian

def A (h t u : ℚ) := t^2+h*u
def B (n h t u : ℚ) := h*t+n*u^2
def C (n h t u : ℚ) := h^2-n*t*u
def M (n h t u : ℚ) := h^3-3*n*h*t*u-n*t^3-n^2*u^3
def j (n h t u : ℚ) := (1-M n h t u)/3
def L (n t u : ℚ) := n*t^3-n^2*u^3

def P (h c k : ℚ) := c+2*h+k
def Q (h c k : ℚ) := 2*c+3-k+h
def G (h c k : ℚ) := c*Q h c k+(1+k)*P h c k
def V (n h t u : ℚ) :=
  A h t u*P h (C n h t u) (j n h t u)+u*Q h (C n h t u) (j n h t u)
def W (n h t u : ℚ) :=
  A h t u*C n h t u-u*(1+j n h t u)

def disc (h c k : ℚ) :=
  4*c^3-3*c^2*h^2+2*(3*k-1)*(3*c*h-2*h^3)+(3*k-1)^2

def phi (h c k l p q : ℚ) :=
    (2*c^3+3*c*h*(3*k-1)+(3*k-1)^2+l*(3*k-1))*p^3
    +3*(c^2*h-c*(3*k-1)+2*h^2*(3*k-1)-c*l)*p^2*q
    +3*(2*c^2-c*h^2+h*(3*k-1)-h*l)*p*q^2
    +(3*c*h-2*h^3+(3*k-1)-l)*q^3

def Z (h c k l : ℚ) :=
  -2*c^3-12*c^2*h+12*c^2*k-18*c*h^2-3*c*h*k-21*c*h-12*c*k-12*c
  -4*h^3+24*h^2*k-24*h^2+12*h*k^2-18*h*k-6*h
  +4*k^3-3*k^2+24*k-9-3*(4*c+2*h+k+3)*l

variable (n h t u : ℚ)

theorem disc_eq : disc h (C n h t u) (j n h t u)=(L n t u)^2 := by
  unfold disc C j M L
  ring

theorem square_form : W n h t u=(B n h t u)^2-4*j n h t u*u := by
  unfold W A C j B M
  ring

theorem shifted_norm (d : ℚ)
    (hn : n≠0)
    (hm : M n h t (u-d/n)=1+d^3/n) :
    W n h t u=(B n h t u-2*d*u)^2 := by
  rw [square_form]
  unfold j M B
  unfold M at hm
  field_simp at hm
  apply mul_left_cancel₀ hn
  linear_combination 4*u/3 * hm

theorem positive_example :
    G 4 (C 3 4 (-3) 4) (j 3 4 (-3) 4) = 5832 ∧
    W 3 4 (-3) 4 = 36^2 ∧ V 3 4 (-3) 4 = 1944 := by
  norm_num [G,C,j,M,W,A,V,P,Q]

set_option maxHeartbeats 2500000

theorem phi_eq (p q : ℚ) :
    phi h (C n h t u) (j n h t u) (L n t u) p q =
    2*n^2*(A h t u*p+u*q)^3 := by
  unfold phi C j M L A
  ring

#print axioms disc_eq
#print axioms square_form
#print axioms shifted_norm
#print axioms positive_example
#print axioms phi_eq

end ThreeCubesResearch.CRHessian
