import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.LinearCombination

/-! Removing a scalar from the differentiated equation at a normalized Gauss weight. -/
namespace ThreeCubesResearch.QC

namespace Jet

open Polynomial

variable {R K : Type*} [CommRing R] [CharP R 3] [CommRing K]

private theorem cube_zero (M : R[X]) : derivative (M^3) = 0 := by
  rw [derivative_pow, CharP.cast_eq_zero R 3, map_zero,zero_mul,zero_mul]

theorem trim (φ : R →+* K) (M P Q : R[X]) (u v w : R)
    (h : Q^3 + P * M^2 - C u * P^3 + C v * (P^2 * Q) = C w)
    (hP : derivative (P.map φ) = 0)
    (hl : ∀ H : R[X], C v ∣ M * H → C v ∣ H)
    (hc : ∀ A B : R[X], C v * A = C v * B → A.map φ = B.map φ) :
    M.map φ ∣ (P.map φ)^2 * derivative (Q.map φ) := by
  have E := congrArg derivative h
  rw [derivative_add,derivative_sub,derivative_add,cube_zero,zero_add,
    derivative_mul,derivative_mul,derivative_C,cube_zero,zero_mul,mul_zero,
    add_zero,sub_zero,derivative_mul,derivative_C,zero_mul,zero_add,derivative_C,
    show M^2=M*M by ring,derivative_mul] at E
  let L := -(derivative P * M + 2 * P * derivative M)
  have hL : M * L = C v * derivative (P^2 * Q) := by
    unfold L
    linear_combination -E
  obtain ⟨H,hH⟩ := hl L ⟨_,hL⟩
  rw [hH,mul_left_comm] at hL
  have h₁ := hc _ _ hL
  rw [Polynomial.map_mul,← derivative_map,Polynomial.map_mul,Polynomial.map_pow,
    derivative_mul,derivative_pow,hP,mul_zero,zero_mul,zero_add] at h₁
  exact ⟨_,h₁.symm⟩

#print axioms trim

end Jet

end ThreeCubesResearch.QC
