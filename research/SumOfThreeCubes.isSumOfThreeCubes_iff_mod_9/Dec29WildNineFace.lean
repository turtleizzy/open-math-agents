import Dec29WildNineNorm

/-! The uncompressed congruence implies a new denominator and degree bound. -/
namespace ThreeCubesResearch.WildNine

open Polynomial
local notation "F" => ZMod 3
local notation "R" => (ZMod 3)[X]
local notation "B" => Polynomial ((ZMod 3)[X])
local notation "P" => C (X : R)

theorem norm_face {D E L V : B} {c : F} {l a : ℕ} {e₀ : R}
    (d : derivative D = 0) (e : derivative E = 0) (s : derivative L = 0)
    (cop : IsCoprime (red D) (red E))
    (sp : red E = expand F (3*l) e₀)
    (hs : red L ≠ 0) (deg : (red L).natDegree < (red D).natDegree)
    (lat : ∀ i : ℕ, (red L).coeff i ≠ 0 →
      ∃ k : ℤ, (a : ℤ) * i = l + 3 * (l : ℤ) * k)
    (eq : L^3 + E^3 + P^l * L * E^2 - E * D^2 =
      C (C c) + P^l * P * V) :
    27 ∣ 3*l := by
  have hn : red (contract 3 L) ≠ 0 := by
    intro h
    rw [← lift_red s, h, map_zero] at hs
    exact hs rfl
  have ht (i : ℕ) (hi : (red (contract 3 L)).coeff i ≠ 0) :
      ∃ k : ℤ, 3 * (a : ℤ) * i = l + 3 * (l : ℤ) * k := by
    have hu : (red L).coeff (i*3) ≠ 0 := by
      rw [← lift_red s, coeff_expand_mul (by decide : 0 < 3)]
      exact hi
    obtain ⟨k, hk⟩ := lat _ hu
    refine ⟨k, ?_⟩
    push_cast at hk
    linear_combination hk
  obtain ⟨k, hk⟩ := ht (red (contract 3 L)).natDegree
    (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hn)
  have h3 : 3 ∣ l := by
    have h : (3 : ℤ) ∣ l := by
      refine ⟨a * (red (contract 3 L)).natDegree - l*k, ?_⟩
      linear_combination -hk
    exact_mod_cast h
  have hE : red (contract 3 E) = expand F l e₀ := by
    apply expand_injective (by decide : 0 < 3)
    rw [lift_red e, sp, expand_mul]
  have cz : derivative (red (contract 3 E)) = 0 := by
    have hc : (l : R) = 0 := (CharP.cast_eq_zero_iff R 3 l).mpr h3
    rw [hE, derivative_expand, hc, zero_mul, mul_zero]
  rw [← lift_red d, ← lift_red e, isCoprime_expand (by decide : 3 ≠ 0)] at cop
  rw [← lift_red d, ← lift_red s, natDegree_expand, natDegree_expand] at deg
  exact twenty_seven cop cz hn (by omega) h3 ht (descend_equation d e s eq)

theorem degree_bound {D₀ : R} {l N : ℕ} (hl : 0 < l) (h : 27 ∣ 3*l)
    (hn : 0 < (expand F (3*l) D₀).natDegree)
    (hd : (expand F (3*l) D₀).natDegree ≤ N) : 27 ≤ N := by
  rw [natDegree_expand] at hn hd
  have hp : 0 < D₀.natDegree := by
    by_contra h0
    rw [show D₀.natDegree = 0 by omega, zero_mul] at hn
    omega
  have hle := Nat.le_mul_of_pos_left (3*l) hp
  have h27 := Nat.le_of_dvd (show 0 < 3*l by omega) h
  omega

#print axioms norm_face
#print axioms degree_bound

end ThreeCubesResearch.WildNine
