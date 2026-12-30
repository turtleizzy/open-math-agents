import Dec30QCJetBlock
import Mathlib.Tactic.LinearCombination

/-! The modular characteristic polynomial of a matrix commuting with a cyclic permutation of triples. -/
namespace ThreeCubesResearch.QC

namespace Jet

open Matrix

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem three_add (h₃ : (3:R)=0) (A : Matrix ι ι R) : A + A + A = 0 := by
  ext i j
  simp only [Matrix.add_apply,Matrix.zero_apply]
  linear_combination A i j * h₃

theorem cycle_charpoly (h₃ : (3:R)=0) (A B C : Matrix ι ι R) :
    (block A B C C A B B C A).charpoly = (A+B+C).charpoly ^ 3 := by
  let P := block (1:Matrix ι ι R) 0 0 1 1 0 1 (-1) 1
  let Q := block (1:Matrix ι ι R) 0 0 (-1) 1 0 1 1 1
  have hp : P * Q = 1 := by
    simp [P,Q,block_mul,three_add h₃,block_one]
  have hq : Q * P = 1 := by
    simp [P,Q,block_mul,three_add h₃,block_one]
  let D := A+B+C
  let T := block D (B-C) C 0 D (B-C) 0 0 D
  let M := block A B C C A B B C A
  have hB : A - B = B-C + (A+B+C) := by
    calc
      A - B = A - B + (B+B+B) := by rw [three_add h₃,add_zero]
      _ = _ := by abel
  have hC : C - A = B-C - (A+B+C) := by
    calc
      C - A = C - A - (C+C+C) := by rw [three_add h₃,sub_zero]
      _ = _ := by abel
  have hA : A = C - (B-C) + (A+B+C) := by
    calc
      A = A + (C+C+C) := by rw [three_add h₃,add_zero]
      _ = _ := by abel
  have hM : M * P = P * T := by
    simp only [M,P,T,D,block_mul,mul_zero,zero_mul,mul_one,one_mul,
      mul_neg,neg_mul,add_zero,zero_add,sub_eq_add_neg]
    simp only [sub_eq_add_neg] at hA hB hC
    congr 1 <;> first | assumption | abel
  calc
    M.charpoly = (M * (P * Q)).charpoly := by rw [hp,mul_one]
    _ = T.charpoly := by
      rw [← Matrix.mul_assoc,hM,charpoly_mul_comm,← Matrix.mul_assoc,hq,one_mul]
    _ = _ := block_tri _ _ _

#print axioms cycle_charpoly

end Jet

end ThreeCubesResearch.QC
