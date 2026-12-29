import Dec29MapThreeGlobal
import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Norm of a function on a cubic slice with its natural power basis. -/
namespace ThreeCubesResearch.BallNorm

open Polynomial Module
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

private theorem repr (e : Basis (Fin 3) R S) (A B C : R)
    {U : S} (h : U=A • e 0+B • e 1+C • e 2) :
    e.repr U 0=A ∧ e.repr U 1=B ∧ e.repr U 2=C := by
  simp [h,map_add,map_smul,Basis.repr_self]

theorem cubic_norm (e : Basis (Fin 3) R S) {z : S} {q : R}
    (h0 : e 0=1) (h1 : e 1=z) (h2 : e 2=z^2)
    (hz : z^3=algebraMap R S q) (a b c : R) :
    Algebra.norm R (a • e 0 + b • e 1 + c • e 2) =
      a^3+q*b^3+q^2*c^3-3*q*a*b*c := by
  let U := a • e 0+b • e 1+c • e 2
  obtain ⟨a0,b0,c0⟩ := repr e a b c (show U*e 0=_ by rw [h0,mul_one]; simp [U,h0])
  obtain ⟨a1,b1,c1⟩ := repr e (q*c) a b (show U*e 1=_ by
    simp only [U,h0,h1,h2,Algebra.smul_def,map_mul]
    linear_combination algebraMap R S c * hz)
  obtain ⟨a2,b2,c2⟩ := repr e (q*b) (q*c) a (show U*e 2=_ by
    simp only [U,h0,h1,h2,Algebra.smul_def,map_mul]
    linear_combination (algebraMap R S b+algebraMap R S c*z)*hz)
  change Algebra.norm R U = _
  rw [Algebra.norm_eq_matrix_det e,Matrix.det_fin_three]
  simp only [Algebra.leftMulMatrix_eq_repr_mul,a0,b0,c0,a1,b1,c1,a2,b2,c2]
  ring

#print axioms cubic_norm

end ThreeCubesResearch.BallNorm
