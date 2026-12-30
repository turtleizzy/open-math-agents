import Dec30NXStepValues

/-! An elementary unit condition for binary quadratics with square discriminant. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

variable {F : Type*} [Field F] {A J C r : F}

theorem root_pair (u : (2:F)≠0) (a : A≠0) (d : r≠0)
    (e : r^2=J^2-4*A*C) :
    ∃ x y : F, x≠y ∧ A*x^2+J*x+C=0 ∧ A*y^2+J*y+C=0 ∧ 2*A*x+J≠0 ∧ 2*A*y+J≠0 := by
  have p (s : F) (_j : s≠0) (g : s^2=J^2-4*A*C) :
      ∃ x : F, A*x^2+J*x+C=0 ∧ 2*A*x+J=s := by
    refine ⟨(s-J)/(2*A),?_,?_⟩
    · field_simp
      linear_combination g
    field_simp
    ring
  obtain ⟨x,b,i⟩ := p _ d e
  obtain ⟨y,c,j⟩ := p _ (neg_ne_zero.mpr d) (by rw [neg_sq,e])
  refine ⟨x,y,?_,b,c,by rw [i];exact d,by rw [j];exact neg_ne_zero.mpr d⟩
  rintro h
  rw [h,j] at i
  exact (mul_ne_zero u d) (by linear_combination -i)

theorem root_unit (u : (2:F)≠0) (a : A≠0) (d : r≠0)
    (e : r^2=J^2-4*A*C) (h : ¬(J+A=0 ∧ C-A=0)) :
    ∃ x : F, A*x^2+J*x+C=0 ∧ 2*A*x+J≠0 ∧ 1-x+x^2≠0 := by
  obtain ⟨x,y,l,b,c,i,j⟩ := root_pair u a d e
  by_cases w : 1-x+x^2=0
  · refine ⟨y,c,j,?_⟩
    intro z
    have k : (J+A)*(x-y)=0 := by linear_combination b - c - A*w + A*z
    have t := (mul_eq_zero.mp k).resolve_right (sub_ne_zero.mpr l)
    exact h ⟨t,by linear_combination b - A*w - x*t⟩
  exact ⟨x,b,i,w⟩

#print axioms root_unit

end Common

end ThreeCubesResearch.NX
