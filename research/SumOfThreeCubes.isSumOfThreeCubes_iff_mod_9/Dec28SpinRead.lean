import Dec28SpinMove

/-! Reading off the two relative norms from a twisted companion matrix. -/
namespace ThreeCubesResearch.Spin
open Matrix Dec26GCMatrix NormGrid

open EisensteinResidual QuadraticAlgebra

def layout (n : ℤ) (B : Vec Eis) : EM :=
  !![B.r,w^2*n*B.t,w*n*B.s; w^2*B.s,w*B.r,n*B.t; w*B.t,B.s,w^2*B.r]

theorem read {n : ℤ} {A : EM} (h : A*embed (shift n) = w • (embed (shift n)*A)) :
    ∃ B : Vec Eis, A=layout n B := by
  have col (i j : Fin 3) := congrFun (congrFun h i) j
  have e01 : A 0 1 = w*(n*A 2 0) := by
    simpa [embed,shift,mul_apply,Fin.sum_univ_three,smul_eq_mul] using col 0 0
  have e11 : A 1 1 = w*A 0 0 := by
    simpa [embed,shift,mul_apply,Fin.sum_univ_three,smul_eq_mul] using col 1 0
  have e21 : A 2 1 = w*A 1 0 := by
    simpa [embed,shift,mul_apply,Fin.sum_univ_three,smul_eq_mul] using col 2 0
  have e02 : A 0 2 = w*(n*A 2 1) := by
    simpa [embed,shift,mul_apply,Fin.sum_univ_three,smul_eq_mul] using col 0 1
  have e12 : A 1 2 = w*A 0 1 := by
    simpa [embed,shift,mul_apply,Fin.sum_univ_three,smul_eq_mul] using col 1 1
  have e22 : A 2 2 = w*A 1 1 := by
    simpa [embed,shift,mul_apply,Fin.sum_univ_three,smul_eq_mul] using col 2 1
  refine ⟨⟨A 0 0,w*A 1 0,w^2*A 2 0⟩,?_⟩
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [layout,e01,e11,e21,e02,e12,e22] <;> ring_nf <;> simp only [w_three,show w^4=w by
      rw [pow_succ,w_three,one_mul],one_mul]

theorem layout_det (n : ℤ) (B : Vec Eis) :
    (layout n B).det = N (n:Eis) B := by
  simp [layout,det_fin_three,N]
  ring_nf
  simp only [w_three,show w^6=1 by rw [show 6=3*2 by decide,pow_mul,w_three,one_pow],
    one_mul,mul_one]
  ring

theorem layout_product (n : ℤ) (B : Vec Eis) :
    let A := layout n B
    (A*bar A) 0 0 = ((R n B).r : Eis) ∧
    (A*bar A) 1 0 = w^2*((R n B).s : Eis) ∧
    (A*bar A) 2 0 = w*((R n B).t : Eis) := by
  have w4 : w^4=w := by rw [pow_succ,w_three,one_mul]
  have w5 : w^5=w^2 := by rw [pow_succ,w4,pow_two]
  have w6 : w^6=1 := by rw [show 6=3*2 by decide,pow_mul,w_three,one_pow]
  refine ⟨?_,?_,?_⟩ <;>
    simp [layout,bar,mul_apply,Fin.sum_univ_three,starRingEnd_apply,star_mul,
      star_pow,w_star,R,polar_cast,norm_eis] <;>
    ring_nf <;> simp only [w_three,w4,w5,w6,one_mul] <;> ring

end ThreeCubesResearch.Spin
