import Dec29ICNOrder

/-! An explicit determinant-one matrix with unit action on the second factor. -/
namespace ThreeCubesResearch.ICN.Tensor.Wild
open Matrix

def p : V ℤ := ![-2, 1, -1]
def q : V ℤ := ![1, 1, 0]
def v₀ : V ℤ := ![-1, 1, -1]

def A : Mat ℤ := !![-5, -9, -6; 3, 4, 3; -2, -3, -2]
def B : Mat ℤ := !![0, -9, -3; 3, 12, 6; -1, -6, -3]
def C : Mat ℤ := !![-8, -30, -15; 10, 27, 15; -5, -15, -8]

theorem fp : f p = 1 := by decide
theorem fq : f q = 1 := by decide
theorem matrix_eq : T p q = A := by
  rw [T, adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem index : J A v₀ = -3 := by
  decide

theorem cube_A : A ^ 3 = 1 + (3 : ℤ) • B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A, B, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

theorem sq_B : B * B = (3 : ℤ) • C := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [B, C, Matrix.mul_apply, Fin.sum_univ_succ]

def vec (j : ℕ) : V ℤ := A ^ j *ᵥ v₀
def value (j : ℕ) : ℤ := f (vec j)
def triple (j : ℕ) : V ℤ := H p q (vec j)

theorem value_zero : value 0 = 1 := by
  rw [value, vec, pow_zero, one_mulVec]
  decide

theorem additive (i j : ℕ) : vec (i+j) = A ^ j *ᵥ vec i := by
  rw [vec, vec, mulVec_mulVec, add_comm, pow_add]

theorem factor (j : ℕ) : G p q (vec j) = -3 := by
  have h := G_index p q v₀
  rw [fp, one_mul, matrix_eq, index] at h
  rw [vec, ← matrix_eq, orbit p q v₀ (by simp [fp]), h, fp, fq]
  simp

theorem level (j : ℕ) : F (triple j) = 3 * value j := by
  rw [triple, compose, factor, value]
  ring

private theorem cube_add (m : ℤ) (X Y : Mat ℤ) (h : X * X = (3 : ℤ) • Y) :
    (1 + (3*m) • X) ^ 3 =
      1 + (9*m) • (X + (9 : ℤ) • (m • Y + m^2 • (Y * X))) := by
  simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_one, Matrix.mul_add,
    Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, h]
  module

private theorem square_add (X : Mat ℤ) :
    ∃ Y, (B + (9 : ℤ) • X) * (B + (9 : ℤ) • X) = (3 : ℤ) • Y := by
  refine ⟨C + (3 : ℤ) • (B * X + X * B) + (27 : ℤ) • (X * X), ?_⟩
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, sq_B]
  module

theorem powers (k : ℕ) :
    ∃ W : Mat ℤ, A ^ (3 ^ (k+1)) = 1 + (3*(3:ℤ)^k) • (B + (9:ℤ) • W) := by
  induction k with
  | zero => exact ⟨0, by simp [cube_A]⟩
  | succ k ih =>
    obtain ⟨W,hW⟩ := ih
    obtain ⟨Y,hY⟩ := square_add W
    refine ⟨W + (3:ℤ)^k • Y + ((3:ℤ)^k)^2 • (Y * (B + (9:ℤ) • W)), ?_⟩
    rw [pow_succ (3 : ℕ) (k+1), pow_mul, hW, cube_add _ _ _ hY, pow_succ (3:ℤ) k]
    module

#print axioms matrix_eq
#print axioms index
#print axioms cube_A
#print axioms sq_B
#print axioms additive
#print axioms factor
#print axioms level
#print axioms powers
end ThreeCubesResearch.ICN.Tensor.Wild
