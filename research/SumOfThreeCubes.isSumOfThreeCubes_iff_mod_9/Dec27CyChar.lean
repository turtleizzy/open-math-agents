import Dec27CyExact

/-! Reading both coefficients of a depressed cubic characteristic polynomial from a matrix cube. -/
namespace ThreeCubesResearch.CycleMatrix
open ThreeFactors NormGrid
noncomputable section

open Polynomial

variable {M : Mat} {b c : ℂ}

def Traceless (M : Mat) (b c : ℂ) : Prop :=
  ∀ t : ℂ, (t • (1:Mat)-M).det = t^3-1+b*t+c

theorem Traceless.cayley (h : Traceless M b c) :
    M^3-1+b • M+c • (1:Mat)=0 := by
  have h₁ : M.charpoly = X^3-1+C b*X+C c := by
    apply Polynomial.funext
    intro t
    rw [Matrix.eval_charpoly,Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal,h t]
    simp
  have e := Matrix.aeval_self_charpoly M
  rw [h₁] at e
  simpa only [map_add,map_sub,map_one,map_mul,map_pow,aeval_C,aeval_X,
    Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul] using e

theorem Traceless.nonscalar (h : Traceless M b c) (hu : M^3=1)
    (t : ℂ) (he : M=t • (1:Mat)) : False := by
  have e (u : ℂ) : (u-t)^3=u^3-1+b*u+c := by
    have e := h u
    rw [he,← sub_smul,Matrix.det_smul,Matrix.det_one,Fintype.card_fin,mul_one] at e
    exact e
  have z : t=0 := by
    linear_combination (1/3)*e 0-(1/6)*e 1-(1/6)*e (-1)
  rw [he,z,zero_smul,zero_pow (by decide : 3≠0)] at hu
  exact zero_ne_one hu

theorem Traceless.cube (h : Traceless M b c) : M^3=1 ↔ b=0 ∧ c=0 := by
  have e := h.cayley
  constructor
  · intro u
    rw [u,sub_self,zero_add] at e
    have h₁ : b=0 := by
      by_contra d
      apply h.nonscalar u (b⁻¹*(-c))
      rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_left e,inv_smul_smul₀ d]
    rw [h₁,zero_smul,zero_add] at e
    exact ⟨h₁,(smul_eq_zero.mp e).resolve_right one_ne_zero⟩
  rintro ⟨rfl,rfl⟩
  simpa [sub_eq_zero] using e

#print axioms Traceless.cube

end
end ThreeCubesResearch.CycleMatrix
