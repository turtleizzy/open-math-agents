import FixedSourceExceptionalSections
import CubicGapExceptionalNodalChord

/-! The residual map with first parameter A is a projective linear
projection followed by a projectivity. Its self-image condition is a quartic. -/
namespace ThreeCubesResearch.FixedSourceExceptionalSelfImage
open CubicGapExceptionalContraction FixedSourceExceptionalFiber
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000
variable {K : Type*} [CommRing K]

def g (f h k X Y : K) := f*X^3+3*h*X^2*Y+3*k*f*X*Y^2+k*h*Y^3
def bx (f h k X Y : K) := -h*(X^2+k*Y^2)-2*k*f*X*Y
def byy (f h k X Y : K) := f*(X^2+k*Y^2)+2*h*X*Y

theorem center (a b c d k X Y : K) :
    curve a b c d k X Y 2 X Y=(X^2-k*Y^2)*CubicGapExceptionalContraction.slope a b c d k X Y := by
  dsimp [curve,polar,CubicGapExceptionalContraction.slope]; ring

theorem tangentCompanion (a b c d k X Y : K) :
    let f := a*k+c; let h := b*k+d
    (bx f h k X Y,byy f h k X Y) =
      (CubicGapExceptionalNodalChord.residual₁ a b c d k (X^2+k*Y^2) (2*X*Y),
       CubicGapExceptionalNodalChord.residual₂ a b c d k (X^2+k*Y^2) (2*X*Y)) := by
  dsimp [bx,byy,CubicGapExceptionalNodalChord.residual₁,CubicGapExceptionalNodalChord.residual₂]
  ext <;> ring

theorem self_condition (a b c d k X Y r j : K) :
    let f := a*k+c; let h := b*k+d; let delta := h^2-k*f^2; let N := X^2-k*Y^2
    let u := bx f h k X Y; let v := byy f h k X Y
    exceptional a b c d k (r*X+j*u) (r*Y+j*v) (r*X-j*u) (r*Y-j*v) =
      N*(r^3*CubicGapExceptionalContraction.slope a b c d k X Y + 3*delta*g f h k X Y*r*j^2 - delta*N*CubicGapExceptionalContraction.slope a b c d k u v*j^3) := by
  dsimp only [exceptional,level,polar,CubicGapExceptionalContraction.slope,g,bx,byy]; ring

theorem distinguished (a b c d k X Y : K) (hS : CubicGapExceptionalContraction.slope a b c d k X Y=0) :
    let f := a*k+c; let h := b*k+d; let N := X^2-k*Y^2
    let u := bx f h k X Y; let v := byy f h k X Y
    let r := N*CubicGapExceptionalContraction.slope a b c d k u v; let j := 3*g f h k X Y
    exceptional a b c d k (r*X+j*u) (r*Y+j*v) (r*X-j*u) (r*Y-j*v)=0 := by
  dsimp only
  rw [self_condition,hS]
  ring

#print axioms center
#print axioms tangentCompanion
#print axioms self_condition
#print axioms distinguished
end ThreeCubesResearch.FixedSourceExceptionalSelfImage
