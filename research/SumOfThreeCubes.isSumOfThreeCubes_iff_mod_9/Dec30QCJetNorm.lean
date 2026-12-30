import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-! Polarization of the cubic norm and the face of projected degree twenty-seven. -/
namespace ThreeCubesResearch.QC

namespace Jet

def N {A : Type*} [CommRing A] (n a b c : A) :=
  a^3+n*b^3+n^2*c^3-3*n*a*b*c

theorem norm_mixed {A : Type*} [CommRing A] (n a b c u v w : A) :
    N n (a+u) (b+v) (c+w) - N n a b c - N n u v w =
      3 * (a*u*(a+u) + n*b*v*(b+v) + n^2*c*w*(c+w) -
        n*(a*b*w+a*v*c+u*b*c+a*v*w+u*b*w+u*v*c)) := by
  unfold N
  ring

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 3500 in
set_option maxHeartbeats 800000 in
theorem classify_face :
    ∀ a b u v : ZMod 3,
      (-a^3 + a*u^2 + 2*u*v = 0) →
      (2*a*v - b^3 + 2*b*u + b*v^2 + 1 = 0) →
      ((u^2=0 ∧ b=0) ∨
        (2*a*u*v + b*u^2 + 2*u + v^2=0 ∧ a+2*b*v=0)) →
      a=0 ∧ b=1 ∧ u=0 ∧ v=0 := by decide

#print axioms norm_mixed
#print axioms classify_face

end Jet

end ThreeCubesResearch.QC
