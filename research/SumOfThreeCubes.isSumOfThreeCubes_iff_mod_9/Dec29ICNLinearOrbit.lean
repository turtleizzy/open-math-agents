import Dec29ICNOrbit

/-! The quadratic output of the unit action follows a linear recurrence. -/
namespace ThreeCubesResearch.ICN.Tensor
open Matrix

variable {R : Type*} [CommRing R]

def L (p q : V R) : Mat R := P q * (P p).adjugate

theorem H_linear (p q v : V R) :
    H p q (T p q *ᵥ v) = (L p q).adjugateᵀ *ᵥ H p q v := by
  have hp : P p * T p q = L p q * P p := by
    rw [T, L, Matrix.mul_assoc (P q), adjugate_mul, ← Matrix.mul_assoc,
      mul_adjugate, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul]
  have hq : P q * T p q = L p q * P q := (Matrix.mul_assoc _ _ _).symm
  rw [H, H, mulVec_mulVec, hp, mulVec_mulVec, hq,
    ← mulVec_mulVec, ← mulVec_mulVec, adjugate_transpose, ← cross_trans,
    transpose_transpose]

namespace Wild

def W : Mat ℤ := !![3, -4, -1; -2, 2, 1; -3, 3, 1]

theorem cofactor_eq : (L p q).adjugateᵀ = W := by
  have he : L p q = !![-1,-1,0; 1,0,3; -2,-1,-2] := by
    rw [L, adjugate_fin_three]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  rw [he, adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem triple_eq (i : ℕ) : triple i = W ^ i *ᵥ ![1,1,1] := by
  induction i with
  | zero =>
    rw [triple, vec, pow_zero, pow_zero, one_mulVec, one_mulVec]
    ext j
    fin_cases j <;> decide
  | succ i ih =>
    rw [triple, additive, pow_one, ← matrix_eq, H_linear, cofactor_eq,
      pow_succ', ← mulVec_mulVec, ← ih]
    rfl

theorem recurrence_cover (n : ℤ) (hn : 9 ∣ n-3) (k : ℕ) :
    ∃! j : ℕ, j < 3^k ∧ (3:ℤ)^(k+2) ∣ n - F (W ^ j *ᵥ ![1,1,1]) := by
  obtain ⟨j,hj,h⟩ := cover n hn k
  refine ⟨j, ⟨hj, by rw [← triple_eq]; exact h⟩, ?_⟩
  rintro i ⟨hi,h'⟩
  rw [← triple_eq] at h'
  have huv (u v : ℕ) (hu : u < 3^k) (hvu : v ≤ u)
      (hv : (3:ℤ)^(k+2) ∣ F (triple u) - F (triple v)) : v = u := by
    have h₁ := (isometry v (u-v) k).mp (by rw [Nat.add_sub_of_le hvu]; exact hv)
    have h₂ := Nat.eq_zero_of_dvd_of_lt h₁ (by omega)
    omega
  rcases le_total i j with hij|hji
  · exact huv j i hj hij (by simpa only [sub_sub_sub_cancel_left] using dvd_sub h' h)
  · exact (huv i j hi hji (by simpa only [sub_sub_sub_cancel_left] using dvd_sub h h')).symm

#print axioms H_linear
#print axioms cofactor_eq
#print axioms triple_eq
#print axioms recurrence_cover
end Wild
end ThreeCubesResearch.ICN.Tensor
