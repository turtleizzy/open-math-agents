import Dec30FormTrace
import Dec30FormBasis

/-! The trace pairing of a sum of cubes in a determinant-one basis. -/
namespace ThreeCubesResearch.Form

open Matrix ICN.Hessian
set_option maxHeartbeats 900000

theorem gram_forms {L : M ℤ} (h : L.det=1) :
    gram (piece (forms L)) = (weights L)ᵀ * weights L := by
  ext i j
  let X := diagonal ((weights L).col i)
  let Y := diagonal ((weights L).col j)
  rw [gram,Matrix.of_apply,forms_piece h,forms_piece h]
  have hp : L.adjugate * X * L * (L.adjugate * Y * L) =
      L.adjugate * (X * Y) * L := by
    simp only [← mul_assoc]
    rw [mul_assoc _ L L.adjugate,left_adj h,mul_one]
  rw [hp,Matrix.trace_mul_cycle,left_adj h,one_mul]
  simp only [X,Y,Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal,Matrix.mul_apply,
    transpose_apply,Matrix.col_apply]

theorem forms_disc {L : M ℤ} (h : L.det=1) (ht : (forms L 0).det≠0) :
    discT (forms L)=(forms L 0).det^2 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 ht)
  rw [← gram_det (forms_symm L) (forms_quartic h),gram_forms h,
    Matrix.det_mul,det_transpose,weights_det h]

#print axioms forms_disc

end ThreeCubesResearch.Form
