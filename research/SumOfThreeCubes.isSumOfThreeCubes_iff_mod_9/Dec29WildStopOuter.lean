import Dec29WildStopDescent

/-! Eliminating the original simultaneous residue conditions without a multiplicity bound. -/
namespace ThreeCubesResearch.WildStop

open Polynomial
local notation "F" => ZMod 3
local notation "R" => (ZMod 3)[X]

theorem cube_C (c : F) : C c ^ 3 = C c := by
  rw [← map_pow, ZMod.pow_card]

theorem of_zero_derivative {f : R} (h : derivative f = 0) : ∃ g : R, f = g^3 := by
  have hmap : (expand F 3).toRingHom = frobenius R 3 := by
    apply Polynomial.ringHom_ext
    · intro c
      change expand F 3 (C c) = C c ^ 3
      rw [expand_C, cube_C]
    · exact expand_X 3
  refine ⟨contract 3 f, ?_⟩
  change f = frobenius R 3 (contract 3 f)
  rw [← hmap]
  exact (expand_contract 3 h (by decide)).symm

variable {A P Q : R} {c : F}

theorem coprime (hc : c ≠ 0) (eq : A ∣ P^2 * Q - (P - C c)^3) :
    IsCoprime A P := by
  obtain ⟨H, hH⟩ := eq
  rw [sub_pow_char, cube_C] at hH
  have hu : C (c⁻¹) * C c = 1 := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  refine ⟨C (c⁻¹) * H, C (c⁻¹) * P * (P-Q), ?_⟩
  linear_combination hu - C (c⁻¹)*hH

theorem cubes (ha : A.natDegree ≠ 0) (hp : IsCoprime A P)
    (h : A^2 * P + Q^3 = 0) :
    ∃ D E : R, A = D^3 ∧ P = E^3 ∧ Q = -(D^2 * E) := by
  have hn : A ≠ 0 := by intro h; simp [h] at ha
  have hd := congrArg derivative h
  rw [derivative_add, Wild.cube_derivative, add_zero, derivative_mul, square_derivative,
    map_zero] at hd
  have eq : derivative A * P = A * derivative P := by
    apply mul_left_cancel₀ hn
    linear_combination -hd
  have dv : A ∣ derivative A := hp.dvd_of_dvd_mul_right ⟨derivative P, eq⟩
  have da : derivative A = 0 := by
    by_contra hz
    exact (natDegree_derivative_lt ha).not_ge (natDegree_le_of_dvd dv hz)
  rw [da, zero_mul] at eq
  have dp := (mul_eq_zero.mp eq.symm).resolve_left hn
  obtain ⟨D, hD⟩ := of_zero_derivative da
  obtain ⟨E, hE⟩ := of_zero_derivative dp
  refine ⟨D, E, hD, hE, eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero (n := 3) ?_)⟩
  rw [add_pow_char]
  rw [hD, hE] at h
  linear_combination h

/-- At a half-integral outer weight the two equations force the
leading polynomial of the half-difference to be constant. -/
theorem outer (hc : c ≠ 0) (h : A^2 * P + Q^3 = 0)
    (eq : A ∣ P^2 * Q - (P - C c)^3) : A.natDegree = 0 := by
  by_contra ha
  have hp := coprime hc eq
  obtain ⟨D, E, hD, hE, hQ⟩ := cubes ha hp h
  rw [hD, hE] at hp
  have cop : IsCoprime D E :=
    (hp.of_isCoprime_of_dvd_left (dvd_pow_self _ (by decide : 3 ≠ 0))).of_isCoprime_of_dvd_right
      (dvd_pow_self _ (by decide : 3 ≠ 0))
  have hdiv : D^3 ∣ E^7 * D^2 - (C c - E)^9 := by
    rw [hD, hE, hQ] at eq
    convert dvd_neg.mpr eq using 1
    rw [show (C c - E)^9 = ((C c - E)^3)^3 by ring, sub_pow_char (C c) E, cube_C]
    ring
  have hz := stop cop hdiv
  rw [hD, natDegree_pow, hz, mul_zero] at ha
  exact ha rfl

#print axioms cubes
#print axioms outer

end ThreeCubesResearch.WildStop
