import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.Abel

/-! Block columns for three-cycle equivariance and a triangular decomposition. -/
namespace ThreeCubesResearch.QC

namespace Jet

open Matrix

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

def block (A B C D E F G H I : Matrix ι ι R) :
    Matrix (ι ⊕ ι ⊕ ι) (ι ⊕ ι ⊕ ι) R :=
  of (Sum.elim (fun i => Sum.elim (A i) (Sum.elim (B i) (C i)))
      (Sum.elim (fun i => Sum.elim (D i) (Sum.elim (E i) (F i)))
        (fun i => Sum.elim (G i) (Sum.elim (H i) (I i)))))

omit [DecidableEq ι] in
theorem block_mul (A B C D E F G H I M N O P Q T U V W : Matrix ι ι R) :
    block A B C D E F G H I * block M N O P Q T U V W =
    block (A*M+B*P+C*U) (A*N+B*Q+C*V) (A*O+B*T+C*W)
      (D*M+E*P+F*U) (D*N+E*Q+F*V) (D*O+E*T+F*W)
      (G*M+H*P+I*U) (G*N+H*Q+I*V) (G*O+H*T+I*W) := by
  ext i j
  rcases i with i|i|i <;> rcases j with j|j|j <;>
    simp [block, Matrix.mul_apply, Fintype.sum_sum_type, add_assoc]

omit [Fintype ι] in
theorem block_one :
    block (1:Matrix ι ι R) 0 0 0 1 0 0 0 1 = 1 := by
  ext i j
  rcases i with i|i|i <;> rcases j with j|j|j <;>
    simp [block, Matrix.one_apply]

theorem block_tri (A B C : Matrix ι ι R) :
    (block A B C 0 A B 0 0 A).charpoly = A.charpoly ^ 3 := by
  let T : Matrix ι (ι ⊕ ι) R := of (fun i => Sum.elim (B i) (C i))
  have h : block A B C 0 A B 0 0 A =
      fromBlocks A T 0 (fromBlocks A B 0 A) := by
    ext i j
    rcases i with i|i|i <;> rcases j with j|j|j <;> rfl
  rw [h,charpoly_fromBlocks_zero₂₁,charpoly_fromBlocks_zero₂₁,pow_succ,pow_two,mul_assoc]

#print axioms block_mul
#print axioms block_one
#print axioms block_tri

end Jet

end ThreeCubesResearch.QC
