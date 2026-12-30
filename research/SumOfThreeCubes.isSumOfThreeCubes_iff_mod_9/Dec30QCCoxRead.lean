import Dec30QCCoxQuad

/-! The rotated equality kills the quadratic coefficient and identifies the third coordinate. -/
namespace ThreeCubesResearch.QC

namespace Cox

open NormGrid EisensteinResidual QuadraticAlgebra FX.Unitary

def lineVec (x d : ℤ) : Vec ℤ := ⟨-x,d,0⟩

variable {P T : Vec ℤ} {n u v X Y Z d : ℤ} {γ : Eis}

theorem norm_lineVec (n x d : ℤ) : N n (lineVec x d)=n*d^3-x^3 := by
  simp only [lineVec,N]
  ring

theorem View.read (h : View P T u v γ) :
    ∃ X Y Z, P=lineVec X P.s ∧ T=lineVec Y P.s ∧ u=Y+Z ∧ v=X+Z ∧ γ=beta X Z := by
  have r : u-P.r=v-T.r := congrArg Vec.r h.line
  have s : 0-P.s=0-T.s := congrArg Vec.s h.line
  have t : 0-P.t=0-T.t := congrArg Vec.t h.line
  have t' : 0-star W*(star W*P.t)=0-(T.t:Eis) := congrArg Vec.t h.turnLine
  rw [←_root_.mul_assoc,←sq,Z2] at t'
  have e : P.t=0 := by
    have a := congrArg im t'
    simp [W,im_mul] at a
    omega
  have r' : (u:Eis)-star W*P.r=star W*γ-T.r := congrArg Vec.r h.turnLine
  refine ⟨-P.r,-T.r,u+T.r,?_,?_,by omega,by omega,?_⟩
  · apply Vec.ext <;> simp [lineVec,e]
  · apply Vec.ext <;> simp only [lineVec,neg_neg] <;> omega
  · apply mul_left_cancel₀ Zne
    rw [beta_eq,Int.cast_neg,Int.cast_add]
    linear_combination -r' - ((u:Eis)+T.r)*Wnorm

theorem cube (h : N n (lineVec Y d)=(X+Z)*(beta X Z).norm) :
    X^3+Y^3+Z^3=n*d^3 := by
  have e : X^3+Z^3=(X+Z)*(beta X Z).norm := pair_cube (beta X Z)
  rw [norm_lineVec] at h
  linear_combination e-h

theorem first_norm {α : ℤ} (h : N n (lineVec X d)=(Y+Z)*α)
    (e : X^3+Y^3+Z^3=n*d^3) (hy : Y+Z ≠ 0) : Y^2-Y*Z+Z^2=α := by
  rw [norm_lineVec] at h
  apply mul_left_cancel₀ hy
  linear_combination e+h

#print axioms View.read
#print axioms cube
#print axioms first_norm

end Cox

end ThreeCubesResearch.QC
