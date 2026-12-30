import Dec30QCJetRam

/-! Ninth powers on the projected difference without a degree comparison. -/
namespace ThreeCubesResearch.QC

namespace Jet

open Polynomial

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "K" => ZMod 3
local notation "B" => (ZMod 3)[X]

theorem ninth_difference (A P Q : B) (k u : K)
    (ha : A ≠ 0) (hc : IsCoprime A P)
    (he : Q = C k + C u * P^3 - P * A^2)
    (hd : A^3 ∣ (P^3)^2 * derivative Q) :
    derivative A = 0 ∧ A ∣ derivative P := by
  have hf : IsCoprime (A^3) ((P^3)^2) := hc.pow_left.pow_right.pow_right
  obtain ⟨G,hG⟩ := hf.dvd_of_dvd_mul_left hd
  have h3 : derivative (P^3) = 0 := by
    rw [derivative_pow,show ((3:ℕ):K) = 0 by decide,map_zero,zero_mul,zero_mul]
  have ht : derivative (A^2) = -(A * derivative A) := by
    rw [derivative_pow,show ((2:ℕ):K) = -1 by decide,map_neg,map_one]
    simp
  rw [he,derivative_sub,derivative_add,derivative_C,derivative_mul,derivative_C,
    h3,derivative_mul,ht] at hG
  have hv : A ∣ P * derivative A := by
    refine ⟨derivative P + A * G,?_⟩
    apply mul_left_cancel₀ ha
    linear_combination hG
  have hA : derivative A = 0 := by
    by_cases h : A.natDegree=0
    · exact derivative_of_natDegree_zero h
    by_contra h₁
    exact (natDegree_derivative_lt h).not_ge
      (natDegree_le_of_dvd (hc.dvd_of_dvd_mul_left hv) h₁)
  refine ⟨hA,-G,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 ha)
  rw [hA] at hG
  linear_combination -hG

theorem ninth_support (A : B) (ha : derivative A = 0)
    {i : ℕ} (hi : (A^3).coeff i ≠ 0) : 9 ∣ i := by
  have h : frobenius (ZMod 3) 3 = RingHom.id _ := by
    ext x
    exact (show ∀ z : K, z^3=z by decide) x
  rw [← map_frobenius_expand 3,h,Polynomial.map_id,
    ← expand_contract 3 ha (by decide),← expand_mul] at hi
  by_contra hn
  rw [coeff_expand (by decide : 0 < 3*3),if_neg hn] at hi
  exact hi rfl

#print axioms ninth_difference
#print axioms ninth_support

end Jet

end ThreeCubesResearch.QC
