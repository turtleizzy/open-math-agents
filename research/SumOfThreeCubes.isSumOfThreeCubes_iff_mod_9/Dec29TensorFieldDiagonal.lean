import Dec29TensorFieldForms

/-! An integral change of coordinates of determinant minus nine and the diagonal coefficients. -/
namespace ThreeCubesResearch.TensorField

variable {R : Type*} [CommRing R] {x y z : R}

theorem basis_det (hx : x^3-3*x^2+3=0) (hy : y=x^2-2*x) (hz : z=3+x-x^2) :
    det 1 x (x-z) 1 y (y-x) 1 z (z-y)= -9 := by
  rw [hy,hz]
  unfold det
  linear_combination -3*x*hx

theorem weights (hx : x^3-3*x^2+3=0) (hy : y=x^2-2*x) (hz : z=3+x-x^2) :
    (1-y)*x^3= -3*(1-z) ∧ (1-z)*y^3= -3*(1-x) := by
  rw [hy,hz]
  exact ⟨by linear_combination (-x^2-x-2)*hx,by linear_combination (x^5 - 4*x^4 + 4*x^3 + x^2 - x + 1)*hx⟩

set_option maxHeartbeats 1200000 in
theorem diagonal (hx : x^3-3*x^2+3=0) (hy : y=x^2-2*x) (hz : z=3+x-x^2)
    (a b c : R) :
    (1-y)*(a+b*x+c*(x-z))^3+(1-z)*(a+b*y+c*(y-x))^3+(1-x)*(a+b*z+c*(z-y))^3 =
      9*form a b c := by
  rw [hy,hz]
  unfold form
  linear_combination (9*a*b^2 + 36*a*b*c + 27*a*c^2 + 9*b^3 + 36*b^2*c + 27*b*c^2 +
    x^5*(b^3 + 3*b^2*c + 3*b*c^2) +
    x^4*(-3*b^3 - 9*b^2*c - 9*b*c^2) +
    x^3*(3*a*b^2 + 6*a*b*c + 3*b^3 + 6*b^2*c) +
    x^2*(-9*a*b^2 - 36*a*b*c - 27*a*c^2 - 6*b^3 - 27*b^2*c - 18*b*c^2) +
    x*(3*a^2*b - 3*a*b^2 + 27*a*c^2 + 18*b^2*c + 45*b*c^2))*hx

#print axioms basis_det
#print axioms weights
#print axioms diagonal

end ThreeCubesResearch.TensorField
