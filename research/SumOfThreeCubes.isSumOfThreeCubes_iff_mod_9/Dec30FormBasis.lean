import Dec30FormTest

/-! Coefficients in a determinant-one basis, and their conjugation identities. -/
namespace ThreeCubesResearch.Form

open Matrix ICN.Hessian
set_option maxHeartbeats 900000

def forms (L : M ℤ) (i : I) := Lᵀ * diagonal (L.col i) * L

theorem entry (L : M ℤ) (i j k : I) : forms L i j k =
    L 0 i*L 0 j*L 0 k + L 1 i*L 1 j*L 1 k + L 2 i*L 2 j*L 2 k := by
  simp only [forms,Matrix.mul_apply,Fin.sum_univ_three,transpose_apply]
  simp
  ring

theorem forms_symm (L : M ℤ) : Symmetric (forms L) := by
  constructor <;> intro i j k <;> simp only [entry] <;> ring

def weights (L : M ℤ) := (diagonal (L.col 0)).adjugate * L

theorem forms_det {L : M ℤ} (h : L.det=1) :
    (forms L 0).det = (diagonal (L.col 0)).det := by
  rw [forms,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,h,one_mul,mul_one]

theorem weights_det {L : M ℤ} (h : L.det=1) :
    (weights L).det=(forms L 0).det^2 := by
  rw [weights,Matrix.det_mul,Matrix.det_adjugate,h,mul_one,forms_det h]
  rfl

theorem left_adj {L : M ℤ} (h : L.det=1) : L*L.adjugate=1 := by
  rw [Matrix.mul_adjugate,h,one_smul]

theorem forms_piece {L : M ℤ} (h : L.det=1) (i : I) :
    piece (forms L) i = L.adjugate * diagonal ((weights L).col i) * L := by
  have hl : (Lᵀ).adjugate * Lᵀ = 1 := by rw [adjugate_mul,det_transpose,h,one_smul]
  have hd : diagonal ((weights L).col i) =
      (diagonal (L.col 0)).adjugate * diagonal (L.col i) := by
    rw [weights,Matrix.adjugate_diagonal,Matrix.diagonal_mul_diagonal]
    congr 1
    funext k
    simp only [Matrix.col_apply,Matrix.diagonal_mul]
  rw [piece,forms,forms,adjugate_mul_distrib,adjugate_mul_distrib,hd]
  simp only [← mul_assoc]
  rw [mul_assoc _ (Lᵀ).adjugate Lᵀ,hl,mul_one]

theorem forms_quartic {L : M ℤ} (h : L.det=1) : quartic (forms L)=0 := by
  have he (i j : I) : sand (forms L) i j =
      Lᵀ * diagonal (fun k => L k i * weights L k j) * L := by
    have hprod : diagonal (fun k => L k i * weights L k j) =
        diagonal (L.col i)*diagonal ((weights L).col j) :=
      (Matrix.diagonal_mul_diagonal _ _).symm
    rw [sand,forms_piece h,forms,hprod]
    simp only [← mul_assoc]
    rw [mul_assoc _ L L.adjugate,left_adj h,mul_one]
  have hh : sand (forms L) 1 2=sand (forms L) 2 1 := by
    rw [he,he]
    have hl : (fun k => L k 1 * weights L k 2)=(fun k => L k 2 * weights L k 1) := by
      funext k
      simp only [weights,Matrix.adjugate_diagonal,Matrix.diagonal_mul]
      ring
    rw [hl]
  rw [quartic,hh,sub_self]

#print axioms forms_quartic

end ThreeCubesResearch.Form
