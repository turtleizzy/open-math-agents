import SecantsAtTwo
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push

/-! A tangent line based at a 2-adically integral point of a cubic surface with
target 2 modulo 4 cannot have an endpoint of exact denominator exponent one. -/
namespace ThreeCubesResearch.IntegralHalfPolar

private def red : ZMod 8 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private theorem square_signatures : ∀ x y z : ZMod 8,
    (x^3+y^3+z^3=2 ∨ x^3+y^3+z^3=6) →
    (x^2=0 ∧ y^2=1 ∧ z^2=1) ∨ (x^2=4 ∧ y^2=1 ∧ z^2=1) ∨
    (x^2=1 ∧ y^2=0 ∧ z^2=1) ∨ (x^2=1 ∧ y^2=4 ∧ z^2=1) ∨
    (x^2=1 ∧ y^2=1 ∧ z^2=0) ∨ (x^2=1 ∧ y^2=1 ∧ z^2=4) := by decide +kernel

private theorem polar_signatures : ∀ a b c : ZMod 8, a^3+b^3+c^3=0 →
    (red a≠0 ∨ red b≠0 ∨ red c≠0) →
    b+c≠4 ∧ a*4+b+c≠4 ∧ a+c≠4 ∧ a+b*4+c≠4 ∧ a+b≠4 ∧ a+b+c*4≠4 := by decide +kernel

theorem polar_eight : ∀ a b c x y z : ZMod 8, a^3+b^3+c^3=0 →
    (red a≠0 ∨ red b≠0 ∨ red c≠0) →
    (x^3+y^3+z^3=2 ∨ x^3+y^3+z^3=6) → a*x^2+b*y^2+c*z^2≠4 := by
  intro a b c x y z h hp hx
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := polar_signatures a b c h hp
  rcases square_signatures x y z hx with
    ⟨xx,yy,zz⟩|⟨xx,yy,zz⟩|⟨xx,yy,zz⟩|⟨xx,yy,zz⟩|⟨xx,yy,zz⟩|⟨xx,yy,zz⟩ <;>
    simp only [xx,yy,zz,mul_zero,mul_one,add_zero,zero_add] <;> assumption

theorem half_point (x y z : ℤ) (sol : x^3+y^3+z^3=114) :
    55956937*x^2-14232281*y^2-55648340*z^2≠228 := by
  have sum8 := congrArg (fun a : ℤ => (a : ZMod 8)) sol
  push_cast at sum8
  intro eq
  have eq8 := congrArg (fun a : ℤ => (a : ZMod 8)) eq
  push_cast at eq8
  have P := polar_eight (55956937 : ZMod 8) (-14232281) (-55648340) x y z (by decide)
    (by decide) (Or.inl (sum8.trans (by decide)))
  apply P
  simpa only [neg_mul,sub_eq_add_neg] using eq8.trans (by decide : (228:ZMod 8)=4)

#print axioms polar_eight
#print axioms half_point
end ThreeCubesResearch.IntegralHalfPolar
