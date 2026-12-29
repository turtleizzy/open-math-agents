import Dec29WildNineShift

/-! The first step in a descent at a half-integral outer weight. -/
namespace ThreeCubesResearch.WildStop

open Polynomial
local notation "F" => ZMod 3
local notation "R" => (ZMod 3)[X]

variable {A B : R} {c : F}

theorem square_derivative (f : R) : derivative (f^2) = -f * derivative f := by
  rw [derivative_pow]
  norm_num only [Nat.reduceSub, pow_one]
  have h : (2 : F) = -1 := by decide
  rw [h, map_neg, map_one, neg_one_mul]

theorem seventh_derivative (f : R) : derivative (f^7) = f^6 * derivative f := by
  have h : ((7 : ℕ) : F) = 1 := by decide
  rw [derivative_pow, h, map_one, one_mul]

theorem ninth_derivative (f : R) : derivative (f^9) = 0 := by
  rw [show f^9 = (f^3)^3 by ring, Wild.cube_derivative]

/-- Reduction of the derivative forces the first polynomial to be
inseparable, then forces the derivative of the second polynomial to vanish modulo it. -/
theorem differential (ha : A.natDegree ≠ 0) (cop : IsCoprime A B)
    (eq : A^3 ∣ B^7 * A^2 - (C c - B)^9) :
    derivative A = 0 ∧ A ∣ derivative B := by
  have hz : A ≠ 0 := by intro h; simp [h] at ha
  obtain ⟨K, hK⟩ := eq
  have hd := congrArg derivative hK
  rw [derivative_sub, ninth_derivative, sub_zero, derivative_mul, seventh_derivative,
    square_derivative, derivative_mul, Wild.cube_derivative, zero_mul, zero_add] at hd
  have h1 : A ∣ B^7 * derivative A := by
    refine ⟨B^6 * derivative B - A * derivative K, ?_⟩
    apply mul_left_cancel₀ hz
    linear_combination -hd
  have h2 := cop.pow_right.dvd_of_dvd_mul_left h1
  have h3 : derivative A = 0 := by
    by_contra h
    exact (natDegree_derivative_lt ha).not_ge (natDegree_le_of_dvd h2 h)
  refine ⟨h3, (cop.pow_right (n := 6)).dvd_of_dvd_mul_left ?_⟩
  refine ⟨derivative K, ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hz)
  rw [h3] at hd
  linear_combination hd

theorem remainder (ha : A.natDegree ≠ 0) (zero : derivative A = 0)
    (d : A ∣ derivative B) : derivative (B % A) = 0 := by
  have h : A ∣ derivative (B % A) := by
    rw [EuclideanDomain.mod_eq_sub_mul_div, derivative_sub, derivative_mul, zero,
      zero_mul, zero_add]
    exact dvd_sub d (dvd_mul_right _ _)
  by_contra hn
  have lo := natDegree_le_of_dvd h hn
  have hi := natDegree_mod_lt B ha
  have ht := natDegree_derivative_le (B % A)
  omega

#print axioms differential
#print axioms remainder

end ThreeCubesResearch.WildStop
