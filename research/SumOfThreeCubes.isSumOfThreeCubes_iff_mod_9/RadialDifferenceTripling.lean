module

public import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Homogeneous tripling polynomials at a fixed integral coordinate difference. -/
namespace ThreeCubesResearch.RadialDifferenceTripling

public def cubic {R : Type*} [CommRing R] (a b : R) := b^3 + 3*a*b^2 - a^3
public def num {R : Type*} [CommRing R] (a b : R) := (2*a+b)*(a^3+6*a*b^2+2*b^3)

public theorem identities {R : Type*} [CommRing R] (a b : R) :
    a^3+6*a*b^2+2*b^3 = 3*a^3+2*cubic a b ∧
    8*cubic a b+3*b^3 = (2*a+b)*(-4*a^2+2*a*b+11*b^2) := by
  dsimp [cubic]
  constructor <;> ring

/-- On the projective parameter line the pole polynomial and the ordinate
numerator have disjoint support in every characteristic other than 2 and 3. -/
public theorem no_common_zero {K : Type*} [Field K] (a b : K)
    (pair : a ≠ 0 ∨ b ≠ 0) (two : (2:K) ≠ 0) (three : (3:K) ≠ 0)
    (pole : a*cubic a b=0) : num a b ≠ 0 := by
  obtain ha | hd := mul_eq_zero.mp pole
  · subst a
    have hb := pair.resolve_left (fun h => h rfl)
    simpa [num] using mul_ne_zero hb (mul_ne_zero two (pow_ne_zero 3 hb))
  have ha : a ≠ 0 := by
    intro h
    subst a
    have hb := pair.resolve_left (fun h => h rfl)
    simpa [cubic] using (pow_ne_zero 3 hb) (by simpa [cubic] using hd)
  have hb : b ≠ 0 := by
    intro h
    subst b
    simpa [cubic] using (pow_ne_zero 3 ha) (by simpa [cubic] using hd)
  have hl : 2*a+b ≠ 0 := by
    intro h
    have hi := (identities a b).2
    rw [h, hd] at hi
    exact (mul_ne_zero three (pow_ne_zero 3 hb)) (by simpa using hi)
  exact mul_ne_zero hl (by
    rw [(identities a b).1, hd, mul_zero, add_zero]
    exact mul_ne_zero three (pow_ne_zero 3 ha))

/-- The homogeneous denominator of the old parameter is disjoint from the
new pole set. -/
public theorem old_disjoint {K : Type*} [Field K] (a : K) (ha : a ≠ 0) :
    a*cubic a 0 ≠ 0 := by
  exact mul_ne_zero ha (by simpa [cubic] using pow_ne_zero 3 ha)

end ThreeCubesResearch.RadialDifferenceTripling

#print axioms ThreeCubesResearch.RadialDifferenceTripling.identities
#print axioms ThreeCubesResearch.RadialDifferenceTripling.no_common_zero
#print axioms ThreeCubesResearch.RadialDifferenceTripling.old_disjoint
