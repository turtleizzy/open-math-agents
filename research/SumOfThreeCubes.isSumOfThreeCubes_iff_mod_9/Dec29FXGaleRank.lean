import Mathlib.LinearAlgebra.Matrix.Rank

/-! Equality of ranks of the two reciprocal diagonal contractions of Gale matrices. -/

namespace ThreeCubesResearch.FX.Gale

open Matrix Module
variable {K m n : Type*} [Field K] [Fintype m] [Fintype n]

omit [Fintype m] in
private theorem rank_null (A : Matrix m n K) :
    A.rank + finrank K (LinearMap.ker A.mulVecLin) = Fintype.card n := by
  simpa only [Matrix.rank, finrank_pi] using A.mulVecLin.finrank_range_add_finrank_ker

private theorem exact {A : Matrix m n K} {B : Matrix n m K}
    (hd : Fintype.card n = Fintype.card m + Fintype.card m)
    (ha : A.rank = Fintype.card m) (hb : B.rank = Fintype.card m) (h : A * B = 0) :
    LinearMap.range B.mulVecLin = LinearMap.ker A.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [LinearMap.range_le_ker_iff, ← mulVecLin_mul, h, mulVecLin_zero]
  · change B.rank = _
    have e := rank_null A
    omega

private theorem ker_dim (A : Matrix m n K) (B : Matrix n m K)
    (hb : B.rank = Fintype.card m) :
    finrank K (LinearMap.ker (A * B).mulVecLin) =
      finrank K ↥(LinearMap.range B.mulVecLin ⊓ LinearMap.ker A.mulVecLin) := by
  have inj : Function.Injective B.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have e := rank_null B
    omega
  rw [mulVecLin_mul, LinearMap.ker_comp]
  have e := (Submodule.equivMapOfInjective B.mulVecLin inj
    (Submodule.comap B.mulVecLin (LinearMap.ker A.mulVecLin))).finrank_eq
  rw [Submodule.map_comap_eq] at e
  exact e

theorem rank_cross {A B : Matrix m n K} {C D : Matrix n m K}
    (hd : Fintype.card n = Fintype.card m + Fintype.card m)
    (ha : A.rank = Fintype.card m) (hb : B.rank = Fintype.card m)
    (hc : C.rank = Fintype.card m) (he : D.rank = Fintype.card m)
    (h₁ : A * D = 0) (h₂ : B * C = 0) :
    (A * C).rank = (B * D).rank := by
  have e := rank_null (A * C)
  have f := rank_null (B * D)
  rw [ker_dim A C hc, exact hd hb hc h₂, inf_comm] at e
  rw [ker_dim B D he, exact hd ha he h₁] at f
  omega

theorem reciprocal_rank {P R : Matrix m n K} {D E : Matrix n n K} [DecidableEq n]
    (hd : Fintype.card n = Fintype.card m + Fintype.card m)
    (hp : P.rank = Fintype.card m) (hr : R.rank = Fintype.card m)
    (hpr : P * Rᵀ = 0) (hde : D * E = 1) :
    (P * D * Pᵀ).rank = (R * E * Rᵀ).rank := by
  have pd : (P * D).rank = Fintype.card m := by
    have lo := rank_mul_le_left (P * D) E
    rw [Matrix.mul_assoc, hde, Matrix.mul_one, hp] at lo
    exact le_antisymm ((rank_mul_le_left _ _).trans hp.le) lo
  have er : (E * Rᵀ).rank = Fintype.card m := by
    have lo := rank_mul_le_right D (E * Rᵀ)
    rw [← Matrix.mul_assoc, hde, Matrix.one_mul, rank_transpose, hr] at lo
    exact le_antisymm ((rank_mul_le_right _ _).trans (R.rank_transpose.trans hr).le) lo
  have h₁ : P * D * (E * Rᵀ) = 0 := by
    rw [Matrix.mul_assoc P, ← Matrix.mul_assoc D, hde, Matrix.one_mul, hpr]
  have h₂ : R * Pᵀ = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using congrArg transpose hpr
  rw [Matrix.mul_assoc R E]
  exact rank_cross hd pd hr (P.rank_transpose.trans hp) er h₁ h₂

theorem gale_rank {P R : Matrix (Fin 3) (Fin 6) K} {d : Fin 6 → K}
    (hp : P.rank = 3) (hr : R.rank = 3) (hpr : P * Rᵀ = 0)
    (hn : ∀ i, d i ≠ 0) :
    (P * diagonal d * Pᵀ).rank = (R * diagonal (fun i => (d i)⁻¹) * Rᵀ).rank := by
  apply reciprocal_rank (by simp) (by simpa) (by simpa) hpr
  rw [diagonal_mul_diagonal]
  simpa only [mul_inv_cancel₀ (hn _)] using
    (show (diagonal fun _ : Fin 6 => (1:K)) = 1 from diagonal_one)

#print axioms rank_cross
#print axioms reciprocal_rank
#print axioms gale_rank

end ThreeCubesResearch.FX.Gale
