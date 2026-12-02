module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace ThreeCubesResearch.PureCubicCofactor

/-- The coefficients of a cube in the basis 1, θ, θ² with θ³ = n. -/
public theorem cube_coordinates {K : Type*} [CommRing K] (θ u v w : K) :
    let n := θ^3
    (u+v*θ+w*θ^2)^3 =
      (u^3+n*v^3+n^2*w^3+6*n*u*v*w) +
      3*(u^2*v+n*v^2*w+n*u*w^2)*θ +
      3*(u^2*w+u*v^2+n*v*w^2)*θ^2 := by
  dsimp
  ring

/-- Cleared derivative equation for the monic cubic with root θ+sθ². -/
public theorem cofactor_primary {K : Type*} [CommRing K] (θ s a : K) :
    let n := θ^3
    let β := θ+s*θ^2
    let V := 1-n*s^3
    let M' := 3*β^2-3*s*n
    (3*a*θ^2*V^2+1+2*n*s^3-3*s*θ)*M' =
      3*θ^2*(a*M'*V^2+(1-2*s*β)*V) := by
  dsimp
  ring

/-- The other affine chart also includes β = θ², when q = 0. -/
public theorem cofactor_dual {K : Type*} [CommRing K] (θ q a : K) :
    let n := θ^3
    let β := q*θ+θ^2
    let V := n-q^3
    let M' := 3*β^2-3*q*n
    (3*a*θ^2*V^2+2*n+q^3-3*q^2*θ)*M' =
      3*θ^2*(a*M'*V^2+(2*β-q^2)*V) := by
  dsimp
  ring

public theorem primary_residues (s u v : ZMod 9)
    (hu : 3*u=3) (hv : 3*v= -3*s)
    (hc : u^3+6*v^3=1+6*s^3) : 3*s=0 := by
  revert s u v
  decide +kernel

public theorem dual_residues (u v : ZMod 9) (hu : 3*u= -3) (hv : 3*v=0) :
    u^3+6*v^3≠2 := by
  revert u v
  decide +kernel

#print axioms cube_coordinates
#print axioms cofactor_primary
#print axioms cofactor_dual
#print axioms primary_residues
#print axioms dual_residues

end ThreeCubesResearch.PureCubicCofactor
