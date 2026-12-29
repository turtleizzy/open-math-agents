import Dec26WildFace

/-! The linear target at weight one half and divisibility after removing a uniformizer. -/
namespace ThreeCubesResearch.WildNine

open Polynomial
local notation "F" => ZMod 3
local notation "R" => (ZMod 3)[X]
local notation "B" => Polynomial ((ZMod 3)[X])
local notation "P" => C (X : R)

theorem no_half_weight (H : R) : H^3 + H ≠ X := by
  intro h
  by_cases ht : H.natDegree = 0
  · have hh := natDegree_add_le (H^3) H
    rw [h, natDegree_X, natDegree_pow, ht] at hh
    omega
  · have lo : H.natDegree < (H^3).natDegree := by rw [natDegree_pow]; omega
    have hn := congrArg natDegree h
    rw [natDegree_add_eq_left_of_natDegree_lt lo, natDegree_pow, natDegree_X] at hn
    omega

noncomputable def red : B →+* R := mapRingHom (evalRingHom (0 : F))

@[simp] theorem red_p : red P = 0 := by
  change map (evalRingHom (0 : F)) (C X) = 0
  simp

@[simp] theorem red_deriv (f : B) : red (derivative f) = derivative (red f) :=
  (derivative_map f (evalRingHom (0 : F))).symm

theorem red_kernel {H : B} (h : red H = 0) : P ∣ H := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [X_dvd_iff, coeff_zero_eq_eval_zero]
  change map (evalRingHom (0 : F)) H = 0 at h
  have e := congrArg (fun f : R => f.coeff i) h
  change (map _ H).coeff i = (0 : R).coeff i at e
  rw [coeff_map, coeff_zero] at e
  exact e

/-- Reduction of a product after removing any power of the uniformizer. -/
theorem after_division {D H Q : B} {l : ℕ} (hd : red D ≠ 0)
    (h : D * H = P ^ l * Q) : red D ∣ red Q := by
  induction l generalizing H with
  | zero =>
    rw [pow_zero, one_mul] at h
    exact ⟨red H, by rw [← h, map_mul]⟩
  | succ l ih =>
    rw [pow_succ', mul_assoc] at h
    have hm := congrArg red h
    rw [map_mul, map_mul, red_p, zero_mul] at hm
    obtain ⟨G, hg⟩ := red_kernel ((mul_eq_zero.mp hm).resolve_left hd)
    rw [hg, mul_left_comm] at h
    exact ih (mul_left_cancel₀ (C_ne_zero.mpr X_ne_zero) h)

theorem jet_cube_derivative (f : B) : derivative (f^3) = 0 := by
  rw [derivative_pow, CharP.cast_eq_zero R 3, map_zero, zero_mul, zero_mul]

#print axioms no_half_weight
#print axioms after_division

end ThreeCubesResearch.WildNine
