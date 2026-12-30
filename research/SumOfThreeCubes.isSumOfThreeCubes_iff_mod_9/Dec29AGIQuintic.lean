import Mathlib.Tactic.Ring

/-! A quintic family of rational sections with a common cubic denominator.
The parameter is y and the level is t. See Dec29AGIQuintic.md. -/

namespace ThreeCubesResearch.AGI.Quintic

set_option maxHeartbeats 3500000

variable {R : Type*} [CommRing R]

def W0 (a b c d e f t : R) := a^2 + 3*d^2 + 2*t*(b*c + 3*e*f)
def W1 (a b c d e f t : R) := 2*(a*b + 3*d*e) + t*(c^2 + 3*f^2)
def W2 (a b c d e f _t : R) := b^2 + 3*e^2 + 2*(a*c + 3*d*f)

def P (a b c d e f t : R) :=
  a^3 - 9*a*d^2 + t*(b^3 - 9*b*e^2) + t^2*(c^3 - 9*c*f^2) -
  3*t*(a*b*c - 3*(d*e*c + d*b*f + a*e*f))
def T (a b c d e f t : R) :=
  a^2*d - d^3 + t*(b^2*e - a*b*f - a*c*e - e^3 + 3*d*e*f - b*c*d) +
  t^2*(c^2*f - f^3)
def N (r s z t : R) := r^3 + t*s^3 + t^2*z^3 - 3*t*r*s*z

theorem norm (a b c d e f t : R) :
    N (W0 a b c d e f t) (W1 a b c d e f t) (W2 a b c d e f t) t =
    P a b c d e f t ^ 2 + 27 * T a b c d e f t ^ 2 := by
  unfold N W0 W1 W2 P T
  ring

theorem factor (r z t : R) :
    (r-t*z)^3 + t^2*(z-r)^3 = (1-t)*N r r z t := by
  unfold N
  ring

theorem chord (p q h l m t : R)
    (hq : q = 4*h^3*t*(1-t)) (hl : l^3 + t^2*m^3 = (1-t)*(p^2+27*q^2)) :
    (9*q+p)^3 + (9*q-p)^3 + (-6*h*t*m)^3 = t*(6*h*l)^3 := by
  calc
    _ = 54*q*(p^2+27*q^2) - 216*h^3*t^3*m^3 := by ring
    _ = 216*h^3*t*((1-t)*(p^2+27*q^2) - t^2*m^3) := by rw [hq]; ring
    _ = _ := by rw [← hl]; ring

def A (x t : R) := 4*x^4*t - 4*x^4 - 93*x^3*t + 164*x^3 -
  69*x^2*t - 1710*x^2 + 158*x*t + 28*x + 64
def B (x t : R) := 2*x^4*t - 2*x^4 - 6*x^3*t + 82*x^3 +
  6*x^2*t - 855*x^2 - 2*x*t + 14*x + 32
def C (x t : R) := 4*x^4*t - 4*x^4 - 12*x^3*t + 83*x^3 +
  12*x^2*t + 396*x^2 - 4*x*t + 190*x + 64
def D (x t : R) := 27*x*t*(x-1)*(x+2)
def E (x t : R) := 9*x*(2*x^2*t + 2*x^2 - 4*x*t - 49*x + 2*t - 34)
def G (x _t : R) := 27*x*(x^2-14*x-14)
def H (y : R) := 9*y*(y^3-1)*(y^6-20*y^3-8)

def pack (op : R → R → R → R → R → R → R → R) (x t : R) :=
  op (A x t) (B x t) (C x t) (D x t) (E x t) (G x t) t

theorem vanish (x t : R) : pack W1 x t = pack W0 x t := by
  unfold pack W0 W1 A B C D E G
  ring

theorem mult (x t : R) :
    pack T x t = 2916*x*(x-1)^3*(x^2-20*x-8)^3*t*(1-t) := by
  unfold pack T A B C D E G
  ring

theorem multCube (y t : R) :
    pack T (y^3) t = 4*H y^3*t*(1-t) := by
  rw [mult]
  unfold H
  ring

def L (y t : R) := pack W0 (y^3) t - t*pack W2 (y^3) t
def M (y t : R) := pack W2 (y^3) t - pack W0 (y^3) t
def X (y t : R) := 9*pack T (y^3) t + pack P (y^3) t
def Y (y t : R) := 9*pack T (y^3) t - pack P (y^3) t
def Z (y t : R) := -6*H y*t*M y t
def Q (y t : R) := 6*H y*L y t

theorem normChart (y t : R) :
    L y t^3 + t^2*M y t^3 = (1-t)*(pack P (y^3) t^2+27*pack T (y^3) t^2) := by
  unfold L M
  rw [factor, ← vanish (y^3) t]
  have h : N (pack W0 (y^3) t) (pack W1 (y^3) t) (pack W2 (y^3) t) t =
      pack P (y^3) t^2 + 27*pack T (y^3) t^2 := norm _ _ _ _ _ _ _
  rw [vanish] at h
  rw [vanish, h]

theorem family (y t : R) : X y t^3 + Y y t^3 + Z y t^3 = t * Q y t^3 :=
  chord _ _ _ _ _ _ (multCube y t) (normChart y t)

theorem pair (y t : R) : X y t + Y y t = 72 * H y^3 * t * (1-t) := by
  unfold X Y
  rw [multCube]
  ring

#print axioms norm
#print axioms factor
#print axioms chord
#print axioms vanish
#print axioms mult
#print axioms multCube
#print axioms normChart
#print axioms family
#print axioms pair

end ThreeCubesResearch.AGI.Quintic
