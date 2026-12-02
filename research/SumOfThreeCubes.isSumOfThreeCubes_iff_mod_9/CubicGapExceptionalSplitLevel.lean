import CubicGapExceptionalTangentChart

/-! Intrinsically, the content-producing level on the diagonal-node
tangent chart is the product of the three tangent-vector coordinates. -/
namespace ThreeCubesResearch.CubicGapExceptionalSplitLevel
open CubicPath CubicGapExceptionalContraction CubicGapExceptionalTangentChart TangentPencil
variable {K : Type*} [CommRing K]

theorem coefficient_zero (n x y z : K) : 3*mix n (J x y z) (U x z)=0 := by
  dsimp [J,lin,U,V,q₁,cross,mix]; ring

theorem factorization (n x y z s t : K) :
    let D := lin s t (U x z) (J x y z)
    level (surface n (U x z)) (3*mix n (U x z) (J x y z)) (3*mix n (J x y z) (U x z))
      (surface n (J x y z)) (twist x y z) s t =
      -3*z^4*(x^3+y^3+z^3)^2*D 0*D 1*D 2 := by
  dsimp [level,polar,twist,cross,q₁,q₂,J,lin,U,V,surface,mix]; ring

theorem split_level (n x y z s t : K) :
    let a := surface n (U x z)
    let b := 3*mix n (U x z) (J x y z)
    let c := 3*mix n (J x y z) (U x z)
    let d := surface n (J x y z)
    let k := twist x y z
    level a b c d k s t =
      3*x^2*z^9*(x^3+z^3)*(x^3+y^3+z^3)^2*t*(s-t*x^2*y^2*z)*(s*x+t*y^2*z^4) := by
  dsimp only
  rw [factorization]
  dsimp [lin,U,V,J,cross,q₁]; ring

#print axioms coefficient_zero
#print axioms factorization
#print axioms split_level
end ThreeCubesResearch.CubicGapExceptionalSplitLevel
