import Dec28SARow
import Dec28SAPade

/-!
Reverse the polynomials in `T^2`, writing `y=1/T^2`. The low-degree trace
remainder avoids needing a series for the relative cubic norm.
-/

namespace ThreeCubesResearch.CubicBalance.SkewAlgebra

variable {K : Type*} [Field K]

def iLead (x : K) := alpha x ^ 4*I₂ x
def iTail (x y : K) := alpha x ^ 2*I₁ x + y*I₀ x
def iHead (x y : K) := iLead x + y*iTail x y
def jHead (x y : K) :=
  c x*iLead x + y*(c x*alpha x ^ 2*I₁ x + f x*iLead x)
def gTail (x y : K) := g₀ x*gamma x +
  y*(G₁ x/delta x ^ 3 + y*(G₀ x/(alpha x ^ 2*delta x ^ 3)))
def gHead (x y : K) := g₀ x + y*gTail x y

variable {x k T s z d : K}

theorem iHead_eq (ht : T ≠ 0) (x : K) :
    evalI x ((alpha x*T)^2) = T^4*iHead x (1/T^2) := by
  unfold evalI iHead iLead iTail
  field_simp [ht]
  ring

theorem jHead_eq (ht : T ≠ 0) (x : K) :
    iLead x*c x*T^2 + (c x*alpha x ^ 2*I₁ x + f x*iLead x) =
      T^2*jHead x (1/T^2) := by
  unfold jHead
  field_simp [ht]

theorem jHead_diff (x y : K) :
    jHead x y - c x*iHead x y = y*(f x*iLead x - y*c x*I₀ x) := by
  unfold jHead iHead iTail
  ring

variable [CharZero K]

theorem Good.iLead_ne (hx : Good x) : iLead x ≠ 0 := by
  unfold iLead I₂
  exact mul_ne_zero (pow_ne_zero _ hx.alpha_ne)
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hx.ha)) hx.hu)


theorem Good.gHead_eq (hx : Good x) (ht : T ≠ 0) :
    evalG x ((alpha x*T)^2) = (alpha x ^ 2*delta x ^ 3)*T^6*gHead x (1/T^2) := by
  unfold evalG gHead gTail g₀ gamma G₂ G₃
  field_simp [ht,hx.alpha_ne,hx.delta_ne,hx.ha]
  ring

set_option maxHeartbeats 800000 in
theorem Good.cancel_two (hx : Good x) (ht : T ≠ 0) :
    evalE x ((alpha x*T)^2) + 3*alpha x*evalI x ((alpha x*T)^2)*(p x*T^2+q x) =
      -3*alpha x*T^2*jHead x (1/T^2) := by
  rw [mul_assoc (-3*alpha x),← jHead_eq ht]
  unfold evalE evalI iLead
  linear_combination alpha x ^ 5*T^6 * coeff₃ x + alpha x ^ 3*T^4 * hx.coeff₂ +
    alpha x*T^2 * hx.coeff₁ + hx.coeff₀

theorem Equations.reversed_norm (he : Equations k x T s z d) (hx : Good x)
    (ht : T ≠ 0) (hs : s ≠ 0) (hk : k ≠ 0) :
    (3*(z/(T*s))^2+1/T^2)*(d*s^2/(k^3*T^4)) = 4*gHead x (1/T^2) := by
  have e := he.norm
  rw [hx.gHead_eq ht] at e
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hx.alpha_ne) (pow_ne_zero 3 hx.delta_ne))
  field_simp [ht,hs,hk]
  linear_combination e

theorem Equations.reversed_trace (he : Equations k x T s z d) (hx : Good x)
    (ht : T ≠ 0) (hs : s ≠ 0) :
    3*iHead x (1/T^2)*(z/(T*s) - p x - (1/T^2)*q x) =
      3*(1/T^2)^2*jHead x (1/T^2) + alpha x*d/(s*T^6) := by
  have e := he.trace
  have c₂ := hx.cancel_two ht
  rw [iHead_eq ht] at e c₂
  apply mul_left_cancel₀ hx.alpha_ne
  field_simp [ht,hs]
  linear_combination -e - s * c₂

#print axioms iHead_eq
#print axioms jHead_eq
#print axioms jHead_diff
#print axioms Good.iLead_ne
#print axioms Good.gHead_eq
#print axioms Good.cancel_two
#print axioms Equations.reversed_norm
#print axioms Equations.reversed_trace

end ThreeCubesResearch.CubicBalance.SkewAlgebra
