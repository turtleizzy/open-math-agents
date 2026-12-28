import Mathlib

/-! For a fiber of size divisible by nine, the cyclotomic power
acting on its labels is a square unit and its cube is one. -/
namespace ThreeCubesResearch.ID.PellSparse

theorem square_mod {h : ℕ} (hh : 3 ∣ h) :
    (1+2*h)^2 ≡ 1+h [MOD 3*h] := by
  symm
  apply (Nat.modEq_iff_dvd' (by nlinarith : 1+h ≤ (1+2*h)^2)).mpr
  obtain ⟨p,rfl⟩ := hh
  refine ⟨1+4*p,?_⟩
  apply Nat.sub_eq_of_eq_add
  ring

theorem cube_mod {h : ℕ} (hh : 3 ∣ h) :
    (1+h)^3 ≡ 1 [MOD 3*h] := by
  symm
  apply (Nat.modEq_iff_dvd' (by exact Nat.one_le_pow _ _ (by omega) : 1 ≤ (1+h)^3)).mpr
  obtain ⟨p,rfl⟩ := hh
  refine ⟨1+3*p+3*p^2,?_⟩
  apply Nat.sub_eq_of_eq_add
  ring

theorem cyclo_unit {h : ℕ} (hh : 3 ∣ h) : Nat.Coprime (3*h) (1+h) := by
  apply Nat.coprime_of_dvd
  intro p hp hd h1
  have h0 := (Nat.modEq_zero_iff_dvd.mpr h1).pow 3
  have hz := (cube_mod hh).of_dvd hd
  exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (by simpa using hz.symm.trans h0))

#print axioms square_mod
#print axioms cube_mod
#print axioms cyclo_unit
end ThreeCubesResearch.ID.PellSparse
