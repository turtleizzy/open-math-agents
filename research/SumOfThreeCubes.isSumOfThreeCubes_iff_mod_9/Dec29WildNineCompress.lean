import Dec29WildNineJet

/-! Differentiate the truncated identity after dividing the surviving exponents by three. -/
namespace ThreeCubesResearch.WildNine

open Polynomial
local notation "F" => ZMod 3
local notation "R" => (ZMod 3)[X]
local notation "B" => Polynomial ((ZMod 3)[X])
local notation "P" => C (X : R)

theorem reduced_divisor {D E L V : B} {c : F} {l : ℕ}
    (hd : red D ≠ 0) (he : derivative (red E) = 0)
    (eq : L^3 + E^3 + P^l * L * E^2 - E * D^2 =
      C (C c) + P^l * P * V) :
    red D ∣ derivative (red L) * red E ^ 2 := by
  have h := congrArg derivative eq
  have hu (j : ℕ) : derivative (P ^ j) = 0 := by
    rw [derivative_pow, derivative_C, mul_zero]
  rw [derivative_sub, derivative_add, derivative_add, jet_cube_derivative,
    jet_cube_derivative, derivative_add, derivative_C, derivative_mul,
    derivative_mul, derivative_mul, derivative_mul, derivative_mul,
    hu, derivative_C, derivative_pow, derivative_pow] at h
  have prod : D * (derivative E * D + E * C (↑(2 : ℕ) : R) * derivative D) =
      P^l * (derivative L * E^2 + L * C (↑(2 : ℕ) : R) * E * derivative E -
        P * derivative V) := by
    norm_num only [Nat.reduceSub, pow_one] at h
    linear_combination -h
  have div := after_division hd prod
  simpa only [map_sub, map_add, map_mul, map_pow, red_deriv, he, red_p, zero_mul,
    mul_zero, add_zero, sub_zero] using div

/-- A compressed critical face forces a factor of 27 in the denominator. -/
theorem twenty_seven {D E L V : B} {c : F} {l a : ℕ}
    (cop : IsCoprime (red D) (red E))
    (he : derivative (red E) = 0)
    (hs : red L ≠ 0) (deg : (red L).natDegree < (red D).natDegree)
    (h3 : 3 ∣ l)
    (lat : ∀ i : ℕ, (red L).coeff i ≠ 0 →
      ∃ k : ℤ, 3 * (a : ℤ) * i = l + 3 * (l : ℤ) * k)
    (eq : L^3 + E^3 + P^l * L * E^2 - E * D^2 =
      C (C c) + P^l * P * V) :
    27 ∣ 3*l := by
  have hd : red D ≠ 0 := by intro h; simp [h] at deg
  have hz := Wild.derivative_vanishes cop deg (reduced_divisor hd he eq)
  have hn : (red L).coeff (red L).natDegree ≠ 0 := by
    rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hs
  obtain ⟨k, hk⟩ := lat _ hn
  obtain ⟨w, hw⟩ := Wild.derivative_support hz hn
  obtain ⟨u, hu⟩ := h3
  have h : (27 : ℤ) ∣ 3 * (l : ℤ) := by
    refine ⟨(a : ℤ)*w - u*k, ?_⟩
    rw [hw, hu] at hk
    rw [hu]
    push_cast at hk ⊢
    linear_combination -3 * hk
  exact_mod_cast h

#print axioms reduced_divisor
#print axioms twenty_seven

end ThreeCubesResearch.WildNine
