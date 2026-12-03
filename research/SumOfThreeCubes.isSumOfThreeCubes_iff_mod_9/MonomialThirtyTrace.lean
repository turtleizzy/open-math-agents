import Mathlib.Tactic

/-! Algebra for the order-thirty rational trace on the level 80⁵. -/

namespace ThreeCubesResearch.MonomialThirtyTrace

variable {K : Type*} [Field K]

theorem quotient {s t r : K} (ht : t ≠ 0) (hs : s^3 = r^5-t^30) :
    let X := t^3-r/t^3
    (s/t^5)^3 = -X*(X^4+5*r*X^2+5*r^2) := by
  dsimp
  field_simp
  linear_combination hs

theorem elliptic_clear {X Y r k : K} (h : Y^3 = -X*(X^4+5*r*X^2+5*r^2))
    (hk : k^2=5) :
    X*(X^2-k*r)^2 = -Y^3-r*(5+2*k)*X^3 := by
  linear_combination h + X*r^2*hk

theorem elliptic_map {X Y r k : K} (h : Y^3 = -X*(X^4+5*r*X^2+5*r^2))
    (hk : k^2=5) (hX : X ≠ 0) :
    (X-k*r/X)^2 = (-Y/X)^3-r*(5+2*k) := by
  field_simp
  linear_combination elliptic_clear h hk

theorem sixth_power [CharZero K] {e k : K} (h : e^2=-(5+k)/2) (hk : k^2=5) :
    e^6 = -5*(5+2*k) := by
  rw [show e^6=(e^2)^3 by ring, h]
  linear_combination -(k+15)/8*hk

theorem isogeny {x y b : K} (h : y^2=x^3+b) :
    y^2*(x^3-8*b)^2 = (x^3+4*b)^3-27*b*x^6 := by rw [h]; ring

theorem differential_numerator {X Y r Y' : K} (h : Y^3= -X*(X^4+5*r*X^2+5*r^2))
    (hd : 3*Y^2*Y' = -(5*X^4+15*r*X^2+5*r^2)) :
    3*Y^2*(X*Y'-Y) = -2*X*(X^4-5*r^2) := by
  linear_combination X*hd - 3*h

theorem rotation_polynomial (t r k : K) (ht : t ≠ 0) :
    ((t^3-r/t^3)^2+k*r)*(t^2+r/t^4)*t^10 =
      t^18+(k-1)*r*t^12+(k-1)*r^2*t^6+r^3 := by
  field_simp
  ring

/-- Trace of (u−u⁻¹)u¹⁹ over the four primitive fifth roots. -/
theorem rotated_trace {u : K} (h5 : u^5=1) (hc : u^4+u^3+u^2+u+1=0) :
    (u-u^4)*u^4+(u^2-u^3)*u^3+(u^3-u^2)*u^2+(u^4-u)*u = 5 := by
  linear_combination (4-u^3-u)*h5 - hc

#print axioms quotient
#print axioms elliptic_clear
#print axioms elliptic_map
#print axioms sixth_power
#print axioms isogeny
#print axioms differential_numerator
#print axioms rotation_polynomial
#print axioms rotated_trace

end ThreeCubesResearch.MonomialThirtyTrace
