import Dec29WildStopDerivative

/-! Reduction modulo the first polynomial and reflection of divisibility under expansion. -/
namespace ThreeCubesResearch.WildStop

open Polynomial
local notation "F" => ZMod 3
local notation "R" => (ZMod 3)[X]

variable {A B : R} {c : F}

theorem derivative_expand_three (f : R) : derivative (expand F 3 f) = 0 := by
  rw [derivative_expand, CharP.cast_eq_zero R 3, zero_mul, mul_zero]

theorem reflect {D E : R} (h : expand F 3 D ∣ expand F 3 E) : D ∣ E := by
  have hin : Function.Injective (expand F 3) := expand_injective (by decide : 0 < 3)
  by_cases hz : D = 0
  · rw [hz, map_zero, zero_dvd_iff] at h
    rw [hin (show expand F 3 E = expand F 3 0 by rw [h, map_zero])]
    exact dvd_zero D
  obtain ⟨f, hf⟩ := h
  have hu := congrArg derivative hf
  rw [derivative_expand_three, derivative_mul, derivative_expand_three, zero_mul, zero_add] at hu
  have he : expand F 3 D ≠ 0 := by
    intro h0
    exact hz (hin (h0.trans (map_zero _).symm))
  have hd := (mul_eq_zero.mp hu.symm).resolve_left he
  refine ⟨contract 3 f, hin ?_⟩
  rw [map_mul, expand_contract 3 hd (by decide), hf]

theorem change_second {B₁ : R} (h : A ∣ B - B₁)
    (eq : A^3 ∣ B^7 * A^2 - (C c - B)^9) :
    A^3 ∣ B₁^7 * A^2 - (C c - B₁)^9 := by
  have h₁ : A^3 ∣ (B^7-B₁^7)*A^2 := by
    rw [pow_succ' A 2]
    exact mul_dvd_mul (h.trans (sub_dvd_pow_sub_pow _ _ _)) dvd_rfl
  have h₂ : A^3 ∣ (C c - B₁)^9 - (C c - B)^9 := by
    have ht : A ∣ (C c - B₁) - (C c - B) := by
      rw [show C c - B₁ - (C c - B) = B-B₁ by ring]
      exact h
    rw [show (9 : ℕ) = 3^2 by decide, ← sub_pow_char_pow]
    exact (pow_dvd_pow A (by decide : 3 ≤ 3^2)).trans (pow_dvd_pow_of_dvd ht _)
  convert dvd_sub (dvd_sub eq h₁) h₂ using 1
  ring

theorem next_coprime (h : IsCoprime A B) : IsCoprime A (B % A) := by
  obtain ⟨u,v,e⟩ := h
  refine ⟨u + v * (B/A), v, ?_⟩
  rw [EuclideanDomain.mod_eq_sub_mul_div]
  linear_combination e

#print axioms reflect
#print axioms change_second
#print axioms next_coprime

end ThreeCubesResearch.WildStop
