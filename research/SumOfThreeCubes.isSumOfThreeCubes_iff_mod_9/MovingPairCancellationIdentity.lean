import AffineCongruenceLattice

/-! Two polynomial identities for varying-target prime cancellation:
an explicit positive two-parameter plane and the unrestricted tangent
construction on the equal-sums cubic fourfold. -/
namespace ThreeCubesResearch.MovingPairCancellationIdentity
open AffineCongruenceLattice

theorem doubled_plane {K : Type*} [CommRing K] (a u v : K) :
    (a*(a^3+2)*u)^3+(-(2*a^3+1)*u)^3+v^3 =
      ((a^3-1)*a*u)^3+((a^3-1)*u)^3+v^3 := by ring

/-- A point on the tangent supplies two new equal cube sums. The source
and direction are arbitrary and need share no individual coordinate. -/
theorem joint_tangent {K : Type*} [CommRing K] (x y u v : Vec K)
    (base : F x = F y) (tangent : polar x u = polar y v) :
    let s := F u - F v
    let t := -3*(polar u x - polar v y)
    F (fun i => s*x i + t*u i) = F (fun i => s*y i + t*v i) := by
  dsimp only
  have expand (x u : Vec K) (s t : K) :
      F (fun i => s*x i+t*u i) =
        s^3*F x+3*s^2*t*polar x u+3*s*t^2*polar u x+t^3*F u := by
    dsimp [F,polar]; ring
  rw [expand,expand,base,tangent]
  ring

#print axioms doubled_plane
#print axioms joint_tangent
end ThreeCubesResearch.MovingPairCancellationIdentity
