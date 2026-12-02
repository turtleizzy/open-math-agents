import Mathlib.Data.ZMod.Basic

/-! Local arithmetic of a primitive chord direction on a flex plane.  At an
odd displacement the endpoints have different two-odd signatures.  At an
even displacement the direction is tangent modulo two, and the mod-four
relations below force the third point outside the affine integral locus. -/
namespace ThreeCubesResearch.FlexPlaneParity

private def red : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

private def twoOdd (x y z : ZMod 2) : Prop :=
  (x=0 ∧ y=1 ∧ z=1) ∨ (x=1 ∧ y=0 ∧ z=1) ∨ (x=1 ∧ y=1 ∧ z=0)

private instance (x y z : ZMod 2) : Decidable (twoOdd x y z) := by unfold twoOdd; infer_instance

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem signature : ∀ x y z : ZMod 4, x^3+y^3+z^3=2 →
    twoOdd (red x) (red y) (red z) := by decide +kernel

theorem odd_step : ∀ x y z u v w : ZMod 2,
    twoOdd x y z → twoOdd (x+u) (y+v) (z+w) →
    (u≠0 ∨ v≠0 ∨ w≠0) → x*u^2+y*v^2+z*w^2=1 ∧ u^3+v^3+w^3=0 := by decide +kernel

theorem even_step : ∀ x y z u v w : ZMod 4,
    x^3+y^3+z^3=2 → (red u≠0 ∨ red v≠0 ∨ red w≠0) →
    (red (u+v+w)=0 ∨ (red x=0 ∧ red u=0)) →
    red (x^2*u+y^2*v+z^2*w)=0 →
    x*u^2+y*v^2+z*w^2=2 ∧ u^3+v^3+w^3=x^2*u+y^2*v+z^2*w := by decide +kernel

#print axioms signature
#print axioms odd_step
#print axioms even_step
end ThreeCubesResearch.FlexPlaneParity
