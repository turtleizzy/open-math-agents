import FiniteDenominators
import Mathlib.NumberTheory.Padics.RingHoms

/-! Integral local solubility of the three-cube equation. The same rational
representation with a p-adic unit denominator supplies a compatible solution
at every power of a given prime. -/

namespace ThreeCubesResearch.LocalSolutions

open SumOfThreeCubes

private theorem mod_nine {n : ℤ} (h : IsSumOfThreeCubes (n : ZMod 9)) :
    ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := by
  obtain ⟨a,b,c,e⟩ := h
  have tab : ∀ x y z : ZMod 9, x^3+y^3+z^3≠4 ∧ x^3+y^3+z^3≠5 := by decide +kernel
  rw [show (9 : ℤ) = (9 : ℕ) from rfl, ← ZMod.intCast_eq_intCast_iff _ _ 9,
    ← ZMod.intCast_eq_intCast_iff _ _ 9,e]
  simpa only [Int.cast_ofNat,not_or] using tab a b c

theorem from_unit {R : Type*} [CommRing R] {n d : ℤ} (hD : IsUnit (d:R))
    (repr : IsSumOfThreeCubes (d^3*n)) : IsSumOfThreeCubes (n:R) := by
  obtain ⟨w,hw⟩ := hD
  obtain ⟨x,y,z,he⟩ := repr
  have e : (d:R)^3*(n:R)=(x:R)^3+(y:R)^3+(z:R)^3 := by exact_mod_cast congrArg (Int.castRingHom R) he
  rw [← hw] at e
  let v : R := ↑w⁻¹
  have inv : v*(w:R)=1 := w.inv_mul
  refine ⟨v*x,v*y,v*z,?_⟩
  calc
    (n:R) = (v*(w:R))^3*(n:R) := by rw [inv,one_pow,one_mul]
    _ = _ := by rw [mul_pow,mul_assoc,e]; ring

theorem finite_iff (n : ℤ) : (∀ m : ℕ, m≠0 → IsSumOfThreeCubes (n : ZMod m)) ↔
    ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := by
  constructor
  · exact fun h => mod_nine (h 9 (by decide))
  intro h m hm
  obtain ⟨d,_,hd,repr⟩ := FiniteDenominators.avoid n h m (Nat.pos_of_ne_zero hm)
  exact from_unit ((ZMod.coe_int_isUnit_iff_isCoprime ..).2 hd) repr

theorem padic_iff (n : ℤ) :
    (∀ (p : ℕ) [Fact p.Prime], IsSumOfThreeCubes (n : ℤ_[p])) ↔
    ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) := by
  constructor
  · intro h
    let : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨x,y,z,he⟩ := h 3
    let f : ℤ_[3] →+* ZMod 9 := PadicInt.toZModPow 2
    exact mod_nine ⟨f x,f y,f z,by simpa using congrArg f he⟩
  intro h p inst
  obtain ⟨d,_,hd,repr⟩ := FiniteDenominators.avoid n h p (Fact.out : p.Prime).pos
  exact from_unit (PadicInt.isUnit_iff.2 (PadicInt.norm_intCast_eq_one_iff.2 hd.symm)) repr

/-- Explicit small rational witnesses cover all primes for 114. -/
theorem local_114 (p : ℕ) [hp : Fact p.Prime] : IsSumOfThreeCubes (114 : ℤ_[p]) := by
  by_cases h : p=3
  · subst p
    apply from_unit (n:=114) (d:=29)
    · apply PadicInt.isUnit_iff.2 (PadicInt.norm_intCast_eq_one_iff.2 _)
      norm_num [Int.isCoprime_iff_gcd_eq_one]
    · exact ⟨-77,-17,148,by norm_num⟩
  · apply from_unit (n:=114) (d:=3)
    · apply PadicInt.isUnit_iff.2 (PadicInt.norm_intCast_eq_one_iff.2 _)
      exact_mod_cast (Nat.coprime_primes (by decide : Nat.Prime 3) hp.out).2 (Ne.symm h)
    · exact ⟨-36,19,35,by norm_num⟩

end ThreeCubesResearch.LocalSolutions
