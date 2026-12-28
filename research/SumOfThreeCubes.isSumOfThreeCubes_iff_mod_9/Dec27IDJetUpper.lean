import Mathlib

/-! Universal bound on the degree of a polynomial cube divisor.
    Applies to all nonconstant rational polynomial substitutions. -/

open Polynomial

namespace ThreeCubesResearch.IDJetUpper

theorem divides {P D : ℚ[X]} {n : ℚ} (hn : n ≠ 0) (h : D^3 ∣ P^3-C n) :
    D^2 ∣ derivative P := by
  obtain ⟨H, h⟩ := h
  have h' := congrArg derivative h
  simp only [map_sub, derivative_C, sub_zero, derivative_mul, derivative_pow] at h'
  norm_num at h'
  refine ⟨C ((3*n)⁻¹) * ((3*derivative D*H + D*derivative H)*P - 3*D*H*derivative P), ?_⟩
  have he : C (3*n) * derivative P =
        D^2 * ((3*derivative D*H + D*derivative H)*P - 3*D*H*derivative P) := by
    rw [map_mul]
    have h₃ : C (3:ℚ) = (3:ℚ[X]) := by exact map_ofNat C 3
    rw [h₃] at h' ⊢
    linear_combination -3 * derivative P * h + P * h'
  have hc : C (3*n) * C ((3*n)⁻¹) = (1 : ℚ[X]) := by
    rw [←map_mul, mul_inv_cancel₀ (by exact mul_ne_zero (by decide) hn), map_one]
  calc
    derivative P = C ((3*n)⁻¹) * (C (3*n) * derivative P) := by
      rw [←mul_assoc,mul_comm (C ((3*n)⁻¹)),hc,one_mul]
    _ = _ := by rw [he]; ring

theorem bound {P D : ℚ[X]} {n : ℚ} (hn : n ≠ 0)
    (hp : P.natDegree ≠ 0) (h : D^3 ∣ P^3-C n) :
    2 * D.natDegree < P.natDegree := by
  have hl := natDegree_le_of_dvd (divides hn h) (mt derivative_eq_zero.mp hp)
  rw [natDegree_pow] at hl
  exact lt_of_le_of_lt hl (natDegree_derivative_lt hp)

#print axioms bound
end ThreeCubesResearch.IDJetUpper
