import Dec29WildNineCompress

/-! Vanishing derivatives for norm terms and descent of the congruence. -/
namespace ThreeCubesResearch.WildNine

open Polynomial
local notation "F" => ZMod 3
local notation "R" => (ZMod 3)[X]
local notation "B" => Polynomial ((ZMod 3)[X])
local notation "P" => C (X : R)

/-- The terms left in a unit norm when the mixed terms and the
nonconstant part of the radicand have higher valuation. -/
noncomputable def pure (u : R) (f g h : B) : B :=
  f^3 + C u * g^3 + C (u^2) * h^3

theorem pure_derivative (u : R) (f g h : B) : derivative (pure u f g h) = 0 := by
  unfold pure
  simp only [derivative_add, derivative_C_mul, jet_cube_derivative, mul_zero, add_zero]

theorem pure_support (u : R) (f g h : B) {i : ℕ}
    (h0 : (pure u f g h).coeff i ≠ 0) : 3 ∣ i := by
  have e := expand_contract 3 (pure_derivative u f g h) (by decide)
  by_contra no
  apply h0
  rw [← e, coeff_expand (by decide : 0 < 3), if_neg no]

theorem remove_scalar {K : B} {m : ℕ} (h : derivative (P^m * K) = 0) :
    derivative K = 0 := by
  rw [← C_pow, derivative_C_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (C_ne_zero.mpr (pow_ne_zero m X_ne_zero))

theorem lift_red {M : B} (h : derivative M = 0) :
    expand F 3 (red (contract 3 M)) = red M := by
  change expand F 3 (map (evalRingHom (0 : F)) _) = _
  rw [← map_expand, expand_contract 3 h (by decide)]
  rfl

theorem descend_equation {D E L V : B} {c : F} {l : ℕ}
    (d : derivative D = 0) (e : derivative E = 0) (s : derivative L = 0)
    (eq : L^3 + E^3 + P^l * L * E^2 - E * D^2 =
      C (C c) + P^l * P * V) :
    (contract 3 L)^3 + (contract 3 E)^3 + P^l * contract 3 L * (contract 3 E)^2 -
      contract 3 E * (contract 3 D)^2 = C (C c) + P^l * P * contract 3 V := by
  have v : derivative V = 0 := by
    apply remove_scalar (m := l+1)
    rw [pow_succ, ← zero_add (derivative _), ← (derivative_C (a := (C c : R))),
      ← map_add, ← eq]
    simp only [derivative_sub, derivative_add, derivative_mul,
      derivative_pow, derivative_C, d, e, s, mul_zero, zero_mul, add_zero, sub_zero]
  apply expand_injective (by decide : 0 < 3)
  simpa only [map_add, map_mul, map_sub, map_pow, expand_C,
    expand_contract 3 d (by decide), expand_contract 3 e (by decide),
    expand_contract 3 s (by decide), expand_contract 3 v (by decide)] using eq

#print axioms pure_support
#print axioms descend_equation

end ThreeCubesResearch.WildNine
