import Dec29ICNSquareBalance

/-! The symmetric determinant obstruction and the two possible
quadratic parts in outer degree three. -/
namespace ThreeCubesResearch.ICN.Binary
open Polynomial

theorem half_cube (w : ℚ) (h : 2*w^3=1) : False := by
  have hw : w≠0 := by intro hw; rw [hw] at h;norm_num at h
  have h₂ : padicValRat 2 2=1 := by simpa using padicValRat.self (p:=2) (by decide)
  have h' := congrArg (padicValRat 2) h
  rw [padicValRat.mul (by norm_num) (pow_ne_zero _ hw),h₂,padicValRat.pow,padicValRat.one] at h'
  norm_num at h'
  omega

theorem quadratic_contact (x y z a b c : ℚ) :
    - (!![z, -y, a; -y, x, b; a, b, -c] : Matrix (Fin 3) (Fin 3) ℚ).det =
      x*a^2+2*y*a*b+z*b^2+(x*z-y^2)*c := by
  rw [Matrix.det_fin_three]
  simp
  ring

theorem normal_det (x y z b d u v w r : ℚ) :
    (!![x+y, b*z, d*z; z, x+u*z, -y+v*z; 0, y+w*z, x-y+r*z] :
      Matrix (Fin 3) (Fin 3) ℚ).det =
      x^3+y^3+(r+u)*x^2*z+(r-v+w)*x*y*z+(-b+r*u-v*w)*x*z^2+
        (-u-v+w)*y^2*z+(b+d+r*u-v*w)*y*z^2+(-b*r+d*w)*z^3 := by
  rw [Matrix.det_fin_three]
  simp
  ring

theorem no_symmetric_det_normal {b d u v w r : ℚ}
    (h₀ : b*v+d*r-d*u+w*(b+d)=0)
    (h₁ : r+u=0) (h₂ : r-v+w=0) (h₃ : -b+r*u-v*w=0)
    (h₄ : b+d+r*u-v*w=0) (h₅ : -b*r+d*w=1) : False := by
  have e : d=-2*b := by linarith only [h₃,h₄]
  have bn : b≠0 := by intro hb;rw [e,hb] at h₅;norm_num at h₅
  have h : b*r=0 := by
    rw [e] at h₀
    linear_combination (2*b*h₁-b*h₂-h₀)/3
  have hr := (mul_eq_zero.mp h).resolve_left bn
  have hw : v=w := by linarith only [hr,h₂]
  rw [e,hr] at h₅
  rw [hw,hr] at h₃
  apply half_cube w
  linear_combination h₅ - 2*w*h₃

theorem no_critical {h z : ℚ} (hn : h≠0) (he : h^3 + 4*z^3=0) : False := by
  apply half_cube (2*(z/h)^2)
  field_simp
  linear_combination (4*z^3-h^3)*he

theorem no_rank_one {P W : Poly} {a b : ℚ} (an : a≠0) (bn : b≠0)
    (pn : P≠0) (h₁ : derivative W=C a*P) (h₂ : derivative P=C b*W) : False := by
  have wn : W≠0 := by
    intro h
    rw [h,map_zero] at h₁
    exact (mul_ne_zero (C_ne_zero.mpr an) pn) h₁.symm
  have dn : derivative W≠0 := h₁ ▸ mul_ne_zero (C_ne_zero.mpr an) pn
  have en : derivative P≠0 := h₂ ▸ mul_ne_zero (C_ne_zero.mpr bn) wn
  have x := natDegree_derivative_lt (derivative_ne_zero.mp dn)
  have y := natDegree_derivative_lt (derivative_ne_zero.mp en)
  rw [h₁,natDegree_C_mul an] at x
  rw [h₂,natDegree_C_mul bn] at y
  exact (lt_asymm x y)

#print axioms half_cube
#print axioms quadratic_contact
#print axioms normal_det
#print axioms no_symmetric_det_normal
#print axioms no_critical
#print axioms no_rank_one
end ThreeCubesResearch.ICN.Binary
