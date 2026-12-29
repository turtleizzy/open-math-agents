import Mathlib

/-! An integral tensor pairing for three cubes and the universal cubic. -/
namespace ThreeCubesResearch.ICN.Tensor
open Matrix

abbrev V (R : Type*) := Fin 3 → R
abbrev Mat (R : Type*) := Matrix (Fin 3) (Fin 3) R

variable {R : Type*} [CommRing R]

def F (x : V R) : R := x 0 ^ 3 + x 1 ^ 3 + x 2 ^ 3
def f (v : V R) : R :=
  v 0 ^ 2 * v 1 - 3 * v 1 ^ 2 * v 2 - 3 * v 2 ^ 2 * v 0 - 6 * v 0 * v 1 * v 2

def M (x : V R) : Mat R :=
  let h := x 0 + x 1 + x 2
  !![0, x 0 + x 1, h;
     x 0 + x 2, h, 0;
     h, 0, -3 * (x 1 + x 2)]

def N (v : V R) : Mat R :=
  !![v 1 + v 2, v 1 + v 2, v 2;
     v 0 + v 1, v 1, v 0 + v 1;
     v 0, v 0 - 3 * v 2, v 0 - 3 * v 2]

def P (p : V R) : Mat R :=
  !![p 1 + p 2, p 0 + p 1, p 0;
     p 2, p 0 + p 1, p 0 - 3 * p 2;
     p 1 + p 2, p 1, p 0 - 3 * p 2]

theorem det_M (x : V R) : (M x).det = -F x := by
  simp [det_fin_three, M, F]
  ring

theorem det_N (v : V R) : (N v).det = -f v := by
  simp [det_fin_three, N, f]
  ring

theorem det_P (p : V R) : (P p).det = f p := by
  simp [det_fin_three, P, f]
  ring

theorem M_mul (x v : V R) : M x *ᵥ v = N v *ᵥ x := by
  ext i
  simp only [Matrix.mulVec, vec3_dotProduct]
  fin_cases i <;> simp [M, N] <;> ring

theorem N_mul (v p : V R) : (N v)ᵀ *ᵥ p = P p *ᵥ v := by
  ext i
  simp only [Matrix.mulVec, vec3_dotProduct]
  fin_cases i <;> simp [N, P] <;> ring

theorem P_mul (p x : V R) : (P p)ᵀ *ᵥ x = (M x)ᵀ *ᵥ p := by
  ext i
  simp only [Matrix.mulVec, vec3_dotProduct]
  fin_cases i <;> simp [P, M] <;> ring

theorem P_diff (p q : V R) (t : R) : P (t • p - q) = t • P p - P q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P] <;> ring

/-- A cofactor identity valid also for a singular matrix. -/
theorem cross_trans (A : Mat R) (u v : V R) :
    (Aᵀ *ᵥ u) ⨯₃ (Aᵀ *ᵥ v) = A.adjugate *ᵥ (u ⨯₃ v) := by
  ext i
  simp only [Matrix.mulVec, vec3_dotProduct, cross_apply]
  fin_cases i <;> simp [adjugate_fin_three] <;> ring

theorem cross_move (A : Mat R) (u v : V R) :
    Aᵀ *ᵥ ((A *ᵥ u) ⨯₃ v) = u ⨯₃ (A.adjugate *ᵥ v) := by
  ext i
  simp only [Matrix.mulVec, vec3_dotProduct, cross_apply]
  fin_cases i <;> simp [adjugate_fin_three] <;> ring

theorem triple_mul (A : Mat R) (u v w : V R) :
    (A *ᵥ u) ⬝ᵥ ((A *ᵥ v) ⨯₃ (A *ᵥ w)) = A.det * (u ⬝ᵥ (v ⨯₃ w)) := by
  have h := cross_trans Aᵀ v w
  rw [transpose_transpose, ← adjugate_transpose] at h
  rw [h, dotProduct_transpose_mulVec, mulVec_mulVec, adjugate_mul,
    smul_mulVec, one_mulVec, dotProduct_comm, smul_dotProduct, smul_eq_mul]

#print axioms det_M
#print axioms det_N
#print axioms det_P
#print axioms M_mul
#print axioms N_mul
#print axioms P_mul
#print axioms P_diff
#print axioms cross_trans
#print axioms cross_move
#print axioms triple_mul
end ThreeCubesResearch.ICN.Tensor
