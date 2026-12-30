import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

/-! A differential test for ninth powers on concentric faces over the residue field. -/
namespace ThreeCubesResearch.QC

namespace Jet

open Polynomial

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3
local notation "B" => (ZMod 3)[X]

theorem monomial_case (M P Q : B) (hp : P ≠ 0)
    (hd : M ∣ P^2 * derivative Q) (hs : 2*P.natDegree+Q.natDegree ≤ M.natDegree) :
    derivative Q = 0 := by
  by_cases hq : Q.natDegree=0
  · exact derivative_of_natDegree_zero hq
  by_contra h
  have h₁ := natDegree_le_of_dvd hd (mul_ne_zero (pow_ne_zero 2 hp) h)
  rw [natDegree_mul (pow_ne_zero 2 hp) h,natDegree_pow] at h₁
  have h₂ := natDegree_derivative_lt hq
  omega

private theorem root_derivative (P : B) (hd : derivative P = 0) :
    (contract 3 P)^3=P := by
  have h : frobenius (ZMod 3) 3 = RingHom.id _ := by
    ext x
    exact (show ∀ z : K, z^3=z by decide) x
  rw [← map_frobenius_expand 3,expand_contract 3 hd (by decide),h,Polynomial.map_id]

private theorem zero_of_self (P : B) (hd : P ∣ derivative P) : derivative P = 0 := by
  by_cases h : P.natDegree=0
  · exact derivative_of_natDegree_zero h
  by_contra h₁
  exact (natDegree_derivative_lt h).not_ge (natDegree_le_of_dvd hd h₁)

theorem ninth_face (A P Q : B) (k u : K)
    (ha : A ≠ 0) (hc : IsCoprime A P)
    (he : Q = C k + C u * P^3 - P * A^2)
    (hd : A^3 ∣ (P^3)^2 * derivative Q)
    (hs : Q.natDegree < (A^3).natDegree) :
    derivative Q = 0 ∧ ∃ L N : B, L^9 = A^3 ∧ N^9 = P^3 := by
  have hq : derivative Q = 0 := by
    by_contra h
    have hf : IsCoprime (A^3) ((P^3)^2) := hc.pow_left.pow_right.pow_right
    have lo := natDegree_le_of_dvd (hf.dvd_of_dvd_mul_left hd) h
    have hi := natDegree_derivative_le Q
    omega
  have h3 : derivative (P^3) = 0 := by
    rw [derivative_pow,show ((3:ℕ):K) = 0 by decide,map_zero,zero_mul,zero_mul]
  have ht : derivative (A^2) = -(A * derivative A) := by
    rw [derivative_pow,show ((2:ℕ):K) = -1 by decide,map_neg,map_one]
    simp
  have h₁ : A * derivative P = P * derivative A := by
    apply mul_left_cancel₀ ha
    have h := hq
    rw [he,derivative_sub,derivative_add,derivative_C,derivative_mul,derivative_C,
      h3,derivative_mul,ht] at h
    linear_combination -h
  have h₂ := zero_of_self A (hc.dvd_of_dvd_mul_left (show A ∣ P * derivative A by
    rw [← h₁]
    exact dvd_mul_right _ _))
  have h₄ : derivative P = 0 := mul_left_cancel₀ ha (by rw [h₁,h₂,mul_zero,mul_zero])
  refine ⟨hq,contract 3 A,contract 3 P,?_,?_⟩
  · rw [show (9:ℕ) = 3*3 by decide,pow_mul,root_derivative A h₂]
  · rw [show (9:ℕ) = 3*3 by decide,pow_mul,root_derivative P h₄]

#print axioms monomial_case
#print axioms ninth_face

end Jet

end ThreeCubesResearch.QC
