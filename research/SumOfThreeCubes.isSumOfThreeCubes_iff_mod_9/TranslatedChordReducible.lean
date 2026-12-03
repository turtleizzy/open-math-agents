import TranslatedChordFlexBrauer

/-! Rational-flex rulings when the primitive sum-zero direction is allowed to vary. -/
namespace ThreeCubesResearch.TranslatedChordReducible
open TranslatedChordLevels (cubes)

def L {R : Type*} [CommRing R] (a b : R) : R := a^2-a*b-b^2

theorem dual_on_flex_pencil {R : Type*} [CommRing R] (a b l m : R) :
    b*(-a-b)*l^2+a*(-a-b)*m^2+a*b*m^2+(a*l+b*m+(-a-b)*m)^2 =
      l*(L a b*l-2*a^2*m) := by unfold L; ring

theorem represented_level {R : Type*} [CommRing R] (a b v w : R) :
    cubes (L a b*v) (-a^2*v+w) (-a^2*v-w) =
      v*((L a b^3-2*a^6)*v^2-6*a^2*w^2) := by unfold cubes; ring

theorem square_gap {R : Type*} [CommRing R] (a b : R) : 5*a^2-4*L a b = (a+2*b)^2 := by
  unfold L
  ring

theorem level_mod_three : ∀ a b v w : ZMod 3,
    v*((L a b^3-2*a^6)*v^2-6*a^2*w^2) = -(a-b)^2*v^3 := by decide +kernel

theorem no_hard_level : ∀ a b v w : ZMod 9, (a-b)*3≠0 →
    let n := v*((L a b^3-2*a^6)*v^2-6*a^2*w^2)
    n≠3 ∧ n≠6 := by decide +kernel

#print axioms dual_on_flex_pencil
#print axioms represented_level
#print axioms square_gap
#print axioms level_mod_three
#print axioms no_hard_level
end ThreeCubesResearch.TranslatedChordReducible
