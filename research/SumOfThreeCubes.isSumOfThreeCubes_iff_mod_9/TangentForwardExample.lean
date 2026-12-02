module

public import TangentSecantMobius
public import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

namespace ThreeCubesResearch.TangentForwardExample

variable {R : Type*} [CommRing R]

public def den (u v : R) := u^3-63*v^3
public def a (u v : R) := u^3+153*v^3
public def b (u v : R) := 2*u^3-180*v^3
public def c (u v : R) := -54*u*v^2

public theorem surface (u v : R) : a u v ^ 3 + b u v ^ 3 + c u v ^ 3 = 9 * den u v ^ 3 := by
  unfold a b c den
  ring

public theorem tangent_plane (u v : R) : a u v + 4*b u v = 9*den u v := by
  unfold a b den
  ring

/-- Projection to the three coordinates (x,z,w) is an isomorphism
on this plane over the rationals. The three directions are collinear. -/
public theorem third_secant (u k v : R) :
    TangentSecantMobius.determinant (a u v,c u v,den u v)
      (a k v,c k v,den k v) (a (-u-k) v,c (-u-k) v,den (-u-k) v)=0 := by
  unfold TangentSecantMobius.determinant a c den
  ring

public def content (u v : ℤ) :=
  Nat.gcd (den u v).natAbs (Nat.gcd (a u v).natAbs (Nat.gcd (b u v).natAbs (c u v).natAbs))

public theorem four_moves :
    Nat.Prime 479431 ∧
    ([79,73,67,61,55]:List ℤ).map (fun u => den u 6) =
      [479431,375409,287155,213373,152767] ∧
    ([79,73,67,61,55]:List ℤ).map (fun u => content u 6) = [1,1,1,1,1] := by
  constructor
  · norm_num
  · decide

end ThreeCubesResearch.TangentForwardExample
#print axioms ThreeCubesResearch.TangentForwardExample.surface
#print axioms ThreeCubesResearch.TangentForwardExample.tangent_plane
#print axioms ThreeCubesResearch.TangentForwardExample.third_secant
#print axioms ThreeCubesResearch.TangentForwardExample.four_moves
