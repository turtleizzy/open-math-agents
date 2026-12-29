import Dec29FXCovariant
import Mathlib.RingTheory.Int.Basic

/-!
Local algebra for the denominator bound on the canonical index coverings.
The first-column argument uses a primitive vector completed to determinant
one. The discriminant congruences can be read in the integers or in a local
ring. The hypotheses on completions of the cubic orders are on paper.
-/

namespace ThreeCubesResearch.FX.Binary

section Local

variable {R : Type*} [CommRing R] {p a b c d : R}

theorem first_column_dvd (hp : Prime p) (ha : p ∣ a) (hh : p ∣ b^2-a*c) :
    p ∣ b := by
  have h : p ∣ b^2 := by
    simpa using dvd_add hh (dvd_mul_of_dvd_left ha c)
  exact hp.dvd_of_dvd_pow h

theorem reduced_dvd (hp : Prime p) (ha : p ∣ a) (hh : p ∣ b^2-a*c) :
    p ∣ dividedDisc a b c d := by
  obtain ⟨B,hB⟩ := first_column_dvd hp ha hh
  obtain ⟨A,hA⟩ := ha
  rw [hA,hB]
  refine ⟨p*A^2*d^2-3*p*B^2*c^2+4*A*c^3+4*p^2*B^3*d-6*p*A*B*c*d,?_⟩
  unfold dividedDisc
  ring

theorem discr_square_mod (hp : Prime p) (ha : p^3 ∣ a) (hh : p ∣ b^2-a*c) :
    ∃ r s : R, -27*dividedDisc a b c d = p^2*(r^2+p*s) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := first_column_dvd hp
    (show p ∣ a by exact ⟨p^2*A, by rw [hA]; ring⟩) hh
  rw [hA,hB]
  refine ⟨9*B*c, -27*(p^3*A^2*d^2+4*A*c^3+4*B^3*d-6*p*A*B*c*d),?_⟩
  unfold dividedDisc
  ring

theorem discr_square_two (hp : Prime (2:R)) (ha : (2:R)^3 ∣ a)
    (hh : (2:R) ∣ b^2-a*c) :
    ∃ r s : R, -27*dividedDisc a b c d = 4*(r^2+8*s) := by
  obtain ⟨A,hA⟩ := ha
  obtain ⟨B,hB⟩ := first_column_dvd hp
    (show (2:R) ∣ a by exact ⟨4*A, by rw [hA]; ring⟩) hh
  rw [hA,hB]
  refine ⟨9*B*c, -27*(2*A^2*d^2+A*c^3+B^3*d-3*A*B*c*d),?_⟩
  unfold dividedDisc
  ring

theorem triple_root_H (hp : Prime p) {t q x y : R} (ht : ¬p ∣ t)
    (hxy : ¬(p ∣ x ∧ p ∣ y))
    (hf : p ∣ dividedCubic 1 0 (-(p*t)) (p^2*q) x y) :
    ∃ h : R, indexH 1 0 (-(p*t)) (p^2*q) x y = p^2*h ∧ ¬p ∣ h := by
  have hx : p ∣ x := by
    apply hp.dvd_of_dvd_pow (n := 3)
    have hh : p ∣ x^3 - dividedCubic 1 0 (-(p*t)) (p^2*q) x y :=
      ⟨3*t*x*y^2-p*q*y^3, by unfold dividedCubic; ring⟩
    simpa using dvd_add hh hf
  have hy : ¬p ∣ y := fun h => hxy ⟨hx,h⟩
  obtain ⟨X,hX⟩ := hx
  rw [hX]
  refine ⟨p*(t*X^2-q*X*y)+(t*y)^2,by unfold indexH; ring,?_⟩
  intro bad
  have h : p ∣ (t*y)^2 := by
    have h1 := dvd_sub bad (dvd_mul_right p (t*X^2-q*X*y))
    rw [show p*(t*X^2-q*X*y)+(t*y)^2-p*(t*X^2-q*X*y) = (t*y)^2 by ring] at h1
    exact h1
  exact hy ((hp.dvd_or_dvd (hp.dvd_of_dvd_pow h)).resolve_left ht)

end Local

theorem scaled_identity {u Q L a b c d x y W V : ℤ} (hu : u ≠ 0)
    (hD : L^6 * dividedDisc a b c d = -27*u^3*Q)
    (hW : L^2 * indexH a b c d x y = 3*u*W)
    (hV : L^3 * indexG a b c d x y = -9*u^2*V) :
    4*W^3-3*u*V^2 = Q * dividedCubic a b c d x y ^ 2 := by
  have hn : (27:ℤ)*u^3 ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero _ hu)
  apply mul_left_cancel₀ hn
  have hg := covariants a b c d x y
  have hx :
      (L^3*indexG a b c d x y)^2 =
      4*(L^2*indexH a b c d x y)^3 +
       L^6 * dividedDisc a b c d * dividedCubic a b c d x y^2 := by
    linear_combination L^6*hg
  rw [hW,hV,hD] at hx
  linear_combination -hx

theorem primitive_denominator {z W : ℤ}
    (h : ∀ p : ℤ, Prime p → p ∣ z → ¬p^2 ∣ W) :
    z^2 ∣ W ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro hz
    by_cases hu : z.natAbs = 1
    · omega
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hu
    have hpi : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
    have hdi : (p:ℤ) ∣ z := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)
    exact False.elim (h p hpi hdi ((pow_dvd_pow_of_dvd hdi 2).trans hz))
  · rintro (rfl|rfl) <;> simp

#print axioms first_column_dvd
#print axioms reduced_dvd
#print axioms discr_square_mod
#print axioms discr_square_two
#print axioms triple_root_H
#print axioms scaled_identity
#print axioms primitive_denominator

end ThreeCubesResearch.FX.Binary
