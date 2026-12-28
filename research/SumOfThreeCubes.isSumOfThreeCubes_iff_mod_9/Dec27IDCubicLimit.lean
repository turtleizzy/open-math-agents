import Mathlib

/-! Algebraic checks at the limiting real branch of the cubic row. -/
namespace ThreeCubesResearch.IDCubic
noncomputable section

def delta (x : ℝ) :=
  x^2*((x-1)^2*(x+2))^2+4*x*(x-1)^3*(2*x*(x-1)^2*(x+2)-3*(x^2-1)^2)

theorem mark_sign (x : ℝ) (h : 0≤delta x) : 0≤x := by
  have e : delta x= -3*x*(x-1)^4*(x^3-4) := by unfold delta; ring
  rw [e] at h
  by_contra! hx
  have h1 : 0< -3*x := mul_pos_of_neg_of_neg (by norm_num) hx
  have h2 : 0<(x-1)^4 := by
    rw [show (x-1)^4=(1-x)^4 by ring]
    exact pow_pos (by linarith) _
  have h3 : x^3-4<0 := by
    have h4 : x^3<0 := by rw [pow_succ]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hx.ne) hx
    linarith
  exact (mul_neg_of_pos_of_neg (mul_pos h1 h2) h3).not_ge h

def limitC (y : ℝ) := y^2-3*y+3
def limitK (y : ℝ) := -(y-3)*(2*y-3)

def jacobian (y : ℝ) :=
  -3*(2*y-3)*y*(3*limitC y*(-10*y^2+36*y-27-2*limitK y)+2*(limitK y)^2)-
  (5*y^2-12*y+9-3*limitC y+limitK y)*9*limitC y*(6*y^2-19*y+12)

theorem jacobian_factor (y : ℝ) :
    jacobian y=6*(y-3)*(2*y-3)*(5*y^4-30*y^3+81*y^2-108*y+54) := by
  unfold jacobian limitC limitK
  ring

theorem jacobian_ne {y : ℝ} (h : 2≤y) (hne : y≠3) : jacobian y≠0 := by
  have h0 : 0≤y-2 := sub_nonneg.mpr h
  have h1 : 0<2*y-3 := by linarith
  rw [jacobian_factor,show 5*y^4-30*y^3+81*y^2-108*y+54=
    5*(y-2)^4+10*(y-2)^3+21*(y-2)^2+16*(y-2)+2 by ring]
  have h2 := sub_ne_zero.mpr hne
  positivity

#print axioms mark_sign
#print axioms jacobian_factor
#print axioms jacobian_ne
end
end ThreeCubesResearch.IDCubic
