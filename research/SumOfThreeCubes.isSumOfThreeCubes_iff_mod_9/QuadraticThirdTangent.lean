import Mathlib.Tactic

/-! Rational degree-two sections from a rational point with two equal
coordinates. The nonzero cross product certifies that the two linear
polynomials in t² defining the third coordinate are independent. -/

namespace ThreeCubesResearch.QuadraticThirdTangent

variable {K : Type*} [Field K] [CharZero K]

theorem tangent_identity {u w l h t : K} (slope : u^2*l=w^2)
    (parameter : h*(3*l*t^2+l^3-4)=6*u*t^2+12*w+6*u*l^2) :
    ((2*u-l*h+h*t)/2)^3+((2*u-l*h-h*t)/2)^3+(w+h)^3=2*u^3+w^3 := by
  linear_combination 3*h*slope*(-1) + (-h^2/4)*parameter

theorem independent {u w : K} (hu : u≠0)
    (hn : 2*u^3+w^3≠0) (hw : u^3+w^3≠0) :
    let l := w^2/u^2
    6*u*(l^3-4)-(12*w+6*u*l^2)*(3*l)≠0 := by
  dsimp only
  intro eq
  have product : u^5*(6*u*((w^2/u^2)^3-4)-
      (12*w+6*u*(w^2/u^2)^2)*(3*(w^2/u^2))) =
      -12*(u^3+w^3)*(2*u^3+w^3) := by field_simp; ring
  rw [eq,mul_zero] at product
  exact mul_ne_zero (mul_ne_zero (by norm_num) hw) hn product.symm

/-- The generic two-descent algebra is the function field of the symmetric cubic. -/
theorem descent_norm {u d q : K} (hu : 2*u^3=d) :
    (12*q*u^2)^3=432*d^2*q^3 := by rw [←hu];ring

end ThreeCubesResearch.QuadraticThirdTangent
