import FixedSourceExceptionalSections

/-! The two distinct marked sections over each split level zero are individually
compatible with scaling the target by a cube. -/
namespace ThreeCubesResearch.FixedSourceExceptionalSectionScaling
open CubicGapExceptionalContraction FixedSourceExceptionalSections
variable {K : Type*} [CommRing K]

theorem covariance (a b c d k X Y s t r : K) :
    let V := first (r^10*k) X Y s t
    let W := second (r^6*a) (r^11*b) (r^16*c) (r^21*d) (r^10*k) X Y s t
    let Q := second a b c d k X (r^5*Y) s (r^5*t)
    (V.1,V.2.1,r^5*V.2.2)=first k X (r^5*Y) s (r^5*t) ∧
    (W.1,W.2.1,r^5*W.2.2)=(r^6*Q.1,r^6*Q.2.1,r^6*Q.2.2) := by
  dsimp [first,second,meet,mixed,polar,cubic]
  constructor <;> ext <;> ring

theorem directions (x y z r : K) :
    let s := (r*x)^2*(r*y)^2*(r*z)
    let v := -(r*y)^2*(r*z)^4
    (s,r^5)=(r^5*(x^2*y^2*z),r^5) ∧ (v,r^5*(r*x))=(r^6*(-y^2*z^4),r^6*x) := by
  dsimp only; constructor <;> ext <;> ring

#print axioms covariance
#print axioms directions
end ThreeCubesResearch.FixedSourceExceptionalSectionScaling
