import Dec29CubeNormFactor

/-! An explicit divisor attached to any solution with nonzero cyclic index. -/
namespace ThreeCubesResearch.CubeNorm

open EisensteinResidual QuadraticAlgebra

variable (x y z : ℤ)

def content := (x+y)*(z^2-z*y+y^2)
def witness : Eis := ⟨(x+y)*z,(x+y)*y⟩

theorem param_base : base (x+y) z ((x+y)*(z-y)) (content x y z)=x^3+y^3+z^3 := by
  unfold base content;ring

theorem param_pole : pole (x+y) z ((x+y)*(z-y)) (content x y z)=content x y z*z := by
  simp [pole,content,face,norm_formula]
  ring

theorem param_edge :
    edge (x+y) z ((x+y)*(z-y)) (content x y z)=
      (content x y z:Eis)*star (witness x y z)*(⟨y,x⟩ : Eis) := by
  rw [edge,param_pole]
  generalize h : content x y z=k
  ext <;> simp [face,axis,witness]
  · rw [←h];unfold content;ring
  · rw [←h];unfold content;ring

theorem param_norm :
    (witness x y z).norm=content x y z*(x+y) := by
  simp [witness,content,norm_formula];ring

theorem param_ne (k : content x y z≠0) : witness x y z≠0 := by
  intro h
  have j := param_norm x y z
  rw [h] at j
  have s : x+y≠0 := (mul_ne_zero_iff.mp k).1
  exact mul_ne_zero k s (by simpa using j.symm)

theorem param_split (k : content x y z≠0) :
    Split (content x y z) (edge (x+y) z ((x+y)*(z-y)) (content x y z))
      (witness x y z) := by
  rw [factor_iff (param_ne x y z k)]
  exact ⟨⟨y,x⟩,param_edge x y z,by rw [param_norm];simp [total,add_comm]⟩

#print axioms param_base
#print axioms param_pole
#print axioms param_edge
#print axioms param_split

end ThreeCubesResearch.CubeNorm
