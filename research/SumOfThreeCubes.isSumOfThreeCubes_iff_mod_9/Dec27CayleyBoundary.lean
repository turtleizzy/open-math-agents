import Dec27CayleyNormal
import Mathlib.Data.ZMod.Basic

/-! Two small reductions for imposing an irreducible boundary cubic and
a fresh ramified prime. -/
namespace ThreeCubesResearch.Cayley

def integralN (x y z : ℤ) := x^2*(z-y)*
  ((y+z)*(x-y-z)^3+2*y*z*(2*x-y-z)*(x-y-z)+2*(y*z)^2)

theorem integral_cast (x y z : ℤ) : (integralN x y z : ℚ)=N x y z := by
  unfold integralN N psi
  push_cast
  rfl

def delta (a b c : ℤ) :=
  (a^3+b^3+c^3)^2-4*((a*b)^3+(b*c)^3+(c*a)^3)

def discAt (x : ℤ) :=
  delta (integralN x 2 1) (integralN 2 1 x) (integralN 1 x 2)

theorem simple :
    discAt 11 % 289=17 ∧ discAt 28 % 289=187 := by decide

theorem specialization :
    integralN 4 2 1= -496 ∧ integralN 2 1 4= -948 ∧ integralN 1 4 2=604 := by decide

theorem inert : ∀ x : ZMod 13, (604:ZMod 13)^3*(x^3+1)-(-496*x-948)^3≠0 := by
  decide

theorem delta_id (a b c : ℤ) :
    let A := c^3-a^3
    let B := -3*a^2*b
    let C := -3*a*b^2
    let D := c^3-b^3
    B^2*C^2-4*A*C^3-4*B^3*D-27*A^2*D^2+18*A*B*C*D= -27*c^6*delta a b c := by
  dsimp [delta]
  ring

theorem specialize (x : ℤ) :
    integralN x 2 1=x^2*(-3*x^3+19*x^2-45*x+37) ∧
    integralN 2 1 x= -4*x^5+20*x^4-40*x^3+40*x^2-12*x-4 ∧
    integralN 1 x 2=x^5-x^4-5*x^3+13*x^2-12*x-4 := by
  unfold integralN
  exact ⟨by ring,by ring,by ring⟩

#print axioms inert
#print axioms delta_id
end ThreeCubesResearch.Cayley
