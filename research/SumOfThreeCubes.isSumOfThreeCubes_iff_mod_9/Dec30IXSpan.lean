import Mathlib

/-! A block determinant for two shifted homogeneous forms and their common multiples. -/
namespace ThreeCubesResearch.IX.Span

open Matrix

variable {R : Type*} [CommRing R] [IsDomain R]
    {a e : Type*} [Fintype a] [DecidableEq a] [Fintype e] [DecidableEq e]

/-- The first block of the extended multiplication matrix. -/
abbrev extend (S : Matrix a a R) (T : Matrix a e R) (D : Matrix e e R) :
    Matrix (a ⊕ e) (a ⊕ e) R := fromBlocks S T 0 D

/-- The columns of the extension have a family of syzygies with the same
invertible-over-the-fraction-field block as the added rows. This gives an
exact factorization for *every* maximal minor and every set of linear
combinations of the columns. -/
theorem factor (S : Matrix a a R) (T : Matrix a e R)
    (D : Matrix e e R) (U K : Matrix (a ⊕ e) e R)
    (hD : D.det ≠ 0) (ker : extend S T D * K + U * D = 0)
    (X : Matrix (a ⊕ e) (a ⊕ e) R) (Y : Matrix e (a ⊕ e) R) :
    (extend S T D * X + U * Y).det = S.det * (fromBlocks X K Y D).det := by
  have h := det_mul (fromBlocks (extend S T D) U 0 (1 : Matrix e e R))
    (fromBlocks X K Y D)
  rw [fromBlocks_multiply, ker, Matrix.zero_mul, Matrix.one_mul, zero_add,
      Matrix.zero_mul, Matrix.one_mul, zero_add, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁,
      det_one, mul_one, extend, det_fromBlocks_zero₂₁] at h
  apply mul_right_cancel₀ hD
  rw [h]
  ring

/-- If the two blocks of a square matrix can be lifted after column
changes of determinants r and s, the cost in divisibility is r*s. -/
theorem two_blocks (S : Matrix a a R) (T : Matrix a e R)
    (D : Matrix e e R) (U K : Matrix (a ⊕ e) e R)
    (hD : D.det ≠ 0) (ker : extend S T D * K + U * D = 0)
    (J : Matrix (a ⊕ e) (a ⊕ e) R)
    (P Q : Matrix (a ⊕ e) (a ⊕ e) R)
    (X : Matrix (a ⊕ e) (a ⊕ e) R) (Y : Matrix e (a ⊕ e) R)
    (lift : J * P * Q = extend S T D * X + U * Y) :
    S.det ∣ P.det * Q.det * J.det := by
  refine ⟨(fromBlocks X K Y D).det, ?_⟩
  rw [← factor S T D U K hD ker, ← lift, det_mul, det_mul]
  ring

#print axioms factor
#print axioms two_blocks

end ThreeCubesResearch.IX.Span
