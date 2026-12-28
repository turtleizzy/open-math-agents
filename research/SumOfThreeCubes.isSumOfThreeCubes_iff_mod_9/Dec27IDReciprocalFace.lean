import Mathlib

/-! The first 3-adic face of a cube sum with a reciprocal monomial level. -/

namespace ThreeCubesResearch.IDReciprocalFace

open Polynomial

variable {k : Type*} [Field k] [CharP k 3]
variable {A D S : k[X]} {e : ℕ} {c : k}

theorem euler (S : k[X]) (c : k) (e : ℕ) :
    C (e : k) * (C c + X ^ e * S ^ 3) - X * derivative (C c + X ^ e * S ^ 3) =
      C ((e : k) * c) := by
  have hS : derivative (S ^ 3) = 0 := by
    rw [derivative_pow, CharP.cast_eq_zero k 3, C_0, zero_mul, zero_mul]
  rw [map_add, derivative_C, derivative_mul, derivative_X_pow, hS, map_mul]
  cases e with
  | zero => simp
  | succ i =>
    rw [Nat.succ_sub_one, pow_succ]
    ring

theorem unit (he : ¬ 3 ∣ e) (hc : c ≠ 0)
    (eq : C c + X ^ e * S ^ 3 = A * D ^ 2) : IsUnit D := by
  have he' : (e : k) ≠ 0 := mt (CharP.cast_eq_zero_iff k 3 e).mp he
  apply isUnit_of_dvd_unit _ (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (mul_ne_zero he' hc)))
  rw [← euler S c e, eq, derivative_mul, derivative_pow D]
  refine ⟨C (e : k) * A * D - X * (derivative A * D + A * C (2 : k) * derivative D), ?_⟩
  norm_num
  ring

theorem first (he : ¬ 3 ∣ e) (hc : c ≠ 0) (hS : S ≠ 0)
    (eq : C c + X ^ e * S ^ 3 = A * D ^ 2) :
    D.natDegree = 0 ∧ A.natDegree = e + 3 * S.natDegree := by
  have hu := unit he hc eq
  have hz := natDegree_eq_zero_of_isUnit hu
  have hn := hu.ne_zero
  have hp : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; exact he (dvd_zero _))
  have h1 : (X ^ e * S ^ 3).natDegree = e + 3 * S.natDegree := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hS),
      natDegree_X_pow, natDegree_pow]
  have h2 : (C c).natDegree < (X ^ e * S ^ 3).natDegree := by
    rw [natDegree_C, h1]
    omega
  have h3 := congrArg natDegree eq
  rw [natDegree_add_eq_right_of_natDegree_lt h2, h1] at h3
  have ha : A ≠ 0 := by
    rintro rfl
    rw [zero_mul, natDegree_zero] at h3
    omega
  rw [natDegree_mul ha (pow_ne_zero _ hn), natDegree_pow, hz] at h3
  exact ⟨hz, by omega⟩

#print axioms first

end ThreeCubesResearch.IDReciprocalFace
