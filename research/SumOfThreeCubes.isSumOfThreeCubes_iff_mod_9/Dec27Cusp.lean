import Mathlib

/-! Quadratic total and two cubic factors at a signed level.
The parameter b rescales the two factors by the same amount. -/

namespace ThreeCubesResearch.Cusp

variable {a b n S V x y z : ℚ}

def T (a n S : ℚ) := 3*a^2*S-a^3-2*n

structure Chart (a b n S V x y z : ℚ) : Prop where
  bn : b ≠ 0
  dn : a^3 ≠ n
  quad : V^2 = 9*a^4-4*(a^3-n)*(2*a+S)
  left : 6*b*x = T a n S + V*(S-a)
  right : 6*b*y = T a n S - V*(S-a)
  third : (a^3-n)*z = 3*b^2

theorem diffSq (h : V^2 = 9*a^4-4*(a^3-n)*(2*a+S)) :
    (T a n S + V*(S-a))*(T a n S - V*(S-a)) = 4*(a^3-n)*(S^3-n) := by
  unfold T
  linear_combination -(S-a)^2*h

theorem Chart.product (h : Chart a b n S V x y z) : 3*x*y*z = S^3-n := by
  have u := diffSq h.quad
  rw [← h.left, ← h.right] at u
  apply mul_left_cancel₀ (show 4*(a^3-n) ≠ 0 by exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr h.dn))
  linear_combination u + 12*x*y*h.third

theorem Chart.sum (h : Chart a b n S V x y z) :
    3*b*(x+y) = T a n S := by
  linear_combination h.left/2+h.right/2

theorem Chart.constant (h : Chart a b n S V x y z) (hb : 2*b = a^2) :
    12*a^2*(a^3-n)*(x+y+z-2*S) = (a^3-4*n)^2 := by
  have u := h.sum
  unfold T at u
  linear_combination 8*(a^3-n)*u + 12*a^2*h.third +
    (9*a^2*(2*b+a^2)-12*(a^3-n)*(x+y))*hb

theorem Chart.exact (h : Chart a b n S V x y z) :
    x+y+z = 2*S ↔ 3*b*(2*S-z) = T a n S := by
  rw [← h.sum, mul_right_inj' (mul_ne_zero (by norm_num) h.bn)]
  constructor <;> intro t <;> linarith

theorem Chart.decode (h : Chart a b n S V x y z) (he : 3*b*(2*S-z) = T a n S) :
    (S-x)^3+(S-y)^3+(S-z)^3 = n := by
  have e := h.exact.mpr he
  have U := h.product
  have t : z = 2*S-x-y := by linarith
  rw [t] at U ⊢
  linear_combination -U

#print axioms Chart.constant
#print axioms Chart.decode
end ThreeCubesResearch.Cusp
