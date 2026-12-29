import Dec29MapThreeOrder

/-! Differentiating the equation left by the translation on the special fiber. -/
namespace ThreeCubesResearch.MapThree

open Polynomial

variable {K : Type*} [Field K] [CharP K 3]
noncomputable section
local notation "R" => Polynomial (K[X])

variable {A B V U W H : Polynomial (K[X])}

def Equation (A U V W H : R) : Prop :=
  W^3+U^2*(1+W)+U*V^2=A^3*H

theorem Residue.chart (h : Residue A B V) :
    Equation A (X*A) V (A+B-1) (X^2+X*(C X)^2) := by
  unfold Residue at h
  unfold Equation
  rw [sub_pow_char _ _ (p:=3),add_pow_char _ _ 3]
  linear_combination h

theorem Equation.left (h : Equation A U V W H) :
    2*U*V*area U V=U^2*area W U-A^3*area H U := by
  unfold Equation at h
  have e := congrArg (fun P => area P U) h
  rw [area_add,area_add,area_cube,area_mul,area_add,area_one,area_sq,
      area_same,area_mul,area_sq,area_same,area_skew V,area_mul,area_cube] at e
  linear_combination -e

theorem Equation.right (h : Equation A U V W H) :
    2*U*(1+W)*area U V=A^3*area H V-U^2*area W V-V^2*area U V := by
  unfold Equation at h
  have e := congrArg (fun P => area P V) h
  rw [area_add,area_add,area_cube,area_mul,area_add,area_one,area_sq,
      area_mul,area_sq,area_same,area_mul,area_cube] at e
  linear_combination e

#print axioms Residue.chart
#print axioms Equation.left
#print axioms Equation.right
end

end ThreeCubesResearch.MapThree
