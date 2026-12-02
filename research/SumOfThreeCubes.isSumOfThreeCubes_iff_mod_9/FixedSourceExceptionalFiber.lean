import CubicGapExceptionalSplitLevel

/-! Fixing the first normalization parameter in the exceptional contraction
turns the moving condition into a plane cubic with two rational marked points. -/
namespace ThreeCubesResearch.FixedSourceExceptionalFiber
open CubicPath CubicGapExceptionalContraction CubicGapExceptionalTangentChart TangentPencil
variable {K : Type*} [CommRing K]

def curve (a b c d k X Y l s t : K) := k*l^2*polar a b c d s t X Y-
  2*k*l*polar a b c d X Y s t+(s^2-k*t^2)*CubicGapExceptionalContraction.slope a b c d k s t

theorem source (a b c d k X Y l s t : K) :
    exceptional a b c d k (l*X-s) (l*Y-t) s t=curve a b c d k X Y l s t := by
  dsimp [exceptional,level,polar,CubicGapExceptionalContraction.slope,curve]; ring

theorem marked (a b c d k X Y : K) :
    curve a b c d k X Y 1 0 0=0 ∧
    curve a b c d k X Y 0 (3*d-b*k) (3*a*k-c)=0 := by
  constructor <;> dsimp [curve,polar,CubicGapExceptionalContraction.slope] <;> ring

theorem covariance (a b c d k r X Y l s t : K) :
    curve (r^6*a) (r^11*b) (r^16*c) (r^21*d) (r^10*k) X Y l s t =
    r^16*curve a b c d k X (r^5*Y) l s (r^5*t) := by dsimp [curve,polar,CubicGapExceptionalContraction.slope]; ring

theorem scaling (n x y z r : K) :
    let u := U x z; let j := J x y z; let u' := U (r*x) (r*z); let j' := J (r*x) (r*y) (r*z);
    surface (r^3*n) u'=r^6*surface n u ∧ 3*mix (r^3*n) u' j'=r^11*(3*mix n u j) ∧
    3*mix (r^3*n) j' u'=r^16*(3*mix n j u) ∧ surface (r^3*n) j'=r^21*surface n j ∧
    twist (r*x) (r*y) (r*z)=r^10*twist x y z := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> dsimp [surface,mix,U,J,V,lin,cross,q₁,q₂,twist] <;> ring

#print axioms source
#print axioms marked
#print axioms covariance
#print axioms scaling
end ThreeCubesResearch.FixedSourceExceptionalFiber
