import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.LinearCombination

/-! A polynomial factor with unit leading coefficient cannot divide a nonzero multiple of its derivative by a scalar. -/
namespace ThreeCubesResearch.QC

namespace Jet

open Polynomial

variable {R : Type*} [CommRing R] {A B G : R[X]}

private theorem regular (ha : IsUnit A.leadingCoeff) (hb : B ≠ 0) :
    A.leadingCoeff*B.leadingCoeff ≠ 0 := by
  intro h
  apply leadingCoeff_ne_zero.mpr hb
  exact ha.mul_left_cancel (h.trans (mul_zero _).symm)

theorem cancel (ha : IsUnit A.leadingCoeff) (h : A*B=0) : B=0 := by
  by_contra hb
  apply regular ha hb
  rw [← leadingCoeff_mul' (regular ha hb),h,leadingCoeff_zero]

theorem factor (ha : IsUnit A.leadingCoeff) (he : IsCoprime A B)
    (h : 3*derivative (A*B)=0) : 3*derivative A=0 := by
  have hd : A ∣ 3*derivative A := by
    apply he.dvd_of_dvd_mul_right
    refine ⟨-3*derivative B,?_⟩
    rw [derivative_mul] at h
    linear_combination h
  by_cases h₀ : A.natDegree=0
  · rw [derivative_of_natDegree_zero h₀,mul_zero]
  have h₁ : (3*derivative A).natDegree < A.natDegree := by
    apply lt_of_le_of_lt natDegree_mul_le
    simpa using natDegree_derivative_lt h₀
  obtain ⟨D,hD⟩ := hd
  rw [hD] at h₁ ⊢
  by_cases hz : D=0
  · rw [hz,mul_zero]
  rw [natDegree_mul' (regular ha hz)] at h₁
  omega

theorem factors (ha : IsUnit A.leadingCoeff) (hb : IsUnit B.leadingCoeff)
    (hab : IsCoprime A B) (hag : IsCoprime A G) (hbg : IsCoprime B G)
    (h : 3*derivative (A*B*G)=0) :
    3*derivative A=0 ∧ 3*derivative B=0 ∧ 3*derivative G=0 := by
  have h₁ := factor ha (hab.mul_right hag) (by rw [← mul_assoc];exact h)
  have h₂ := factor hb (hab.symm.mul_right hbg) (by rw [← mul_assoc,mul_comm B];exact h)
  refine ⟨h₁,h₂,cancel hb (cancel ha ?_)⟩
  rw [derivative_mul,derivative_mul] at h
  linear_combination h-B*G*h₁-A*G*h₂

#print axioms cancel
#print axioms factor
#print axioms factors

end Jet

end ThreeCubesResearch.QC
