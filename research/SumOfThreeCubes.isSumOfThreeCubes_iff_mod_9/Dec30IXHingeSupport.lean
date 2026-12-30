import Mathlib

/-! Support tests for the change with inactive left denominator. -/
namespace ThreeCubesResearch.IX.Hinge

open Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- The next-to-constant term of a shifted power survives in characteristic zero. -/
theorem first {c r : K} {m : ℕ} (hc : c ≠ 0) (hr : r ≠ 0) (hm : 0 < m) :
    (C c * (X + C r)^m).coeff 1 ≠ 0 := by
  rw [coeff_C_mul, coeff_X_add_C_pow, Nat.choose_one_right]
  exact mul_ne_zero hc (mul_ne_zero (pow_ne_zero _ hr) (Nat.cast_ne_zero.mpr hm.ne'))

/-- At a tied order, a constant (including zero) cannot suppress
the first positive coefficient on the denominator side. -/
theorem tied {D : K[X]} {a c r z : K} {m : ℕ}
    (hc : c ≠ 0) (hr : r ≠ 0) (hm : 0 < m)
    (h : C a * D - C c * (X + C r)^m = C z) :
    D.coeff 1 ≠ 0 := by
  intro hD
  have h₁ := congrArg (fun f : K[X] => f.coeff 1) h
  change (C a * D - C c * (X + C r)^m).coeff 1 = (C z).coeff 1 at h₁
  rw [coeff_sub, coeff_C_mul, hD, mul_zero, zero_sub] at h₁
  apply first hc hr hm
  simpa using h₁

/-- The denominator cannot disappear beyond the competing order
if the cross has constant leading reduction at that order. -/
theorem missing {c r z : K} {m : ℕ}
    (hc : c ≠ 0) (hr : r ≠ 0) (hm : 0 < m)
    (h : C c * (X + C r)^m = C z) : False := by
  apply first hc hr hm
  rw [h]
  simp

omit [CharZero K] in
/-- When the denominator alone controls the cross, its constant coefficient
is active if that of the cross is. -/
theorem early {D : K[X]} {a : K}
    (h : (C a * D).coeff 0 ≠ 0) : D.coeff 0 ≠ 0 := by
  intro hD
  apply h
  simp [hD]

omit [CharZero K] in
/-- The exterior determinant has no low indices if each product avoids them. -/
theorem projected {A B C₀ D : K[X]} {d : ℕ}
    (hA : X^(d+2) ∣ A) (hB : X^d ∣ B) :
    X^d ∣ A*C₀ - B*D := by
  exact dvd_sub (dvd_mul_of_dvd_left ((pow_dvd_pow X (by omega : d ≤ d+2)).trans hA) _)
    (dvd_mul_of_dvd_left hB _)

/-- The saturated outgoing cross and the still monomial incoming cross
cannot produce a residual with four vanishing low coefficients. -/
theorem obstruction {G F : K[X]} {d e : ℕ} {a c r : K}
    (hc : c ≠ 0) (hr : r ≠ 0) (he : 0 < e)
    (hG : X^d ∣ G) (hF : X^4 ∣ F)
    (h : G * F = X^(d+2) * (C a + C c * (X + C r)^e)) : False := by
  have hd := mul_dvd_mul hG hF
  rw [h, ← pow_add, show d+4 = (d+2)+2 by omega, pow_add _ (d+2) 2] at hd
  have h₂ := (mul_dvd_mul_iff_left (pow_ne_zero (d+2) (X_ne_zero (R:=K)))).mp hd
  have h₁ := X_pow_dvd_iff.mp h₂ 1 (by decide)
  apply first hc hr he
  simpa using h₁

#print axioms first
#print axioms tied
#print axioms missing
#print axioms early
#print axioms projected
#print axioms obstruction

end ThreeCubesResearch.IX.Hinge
