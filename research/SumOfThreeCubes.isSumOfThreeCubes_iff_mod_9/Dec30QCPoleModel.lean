import Dec30QCTrigonal

/-! The nonic pole curve as two cube roots on an elliptic curve, the quartic quotient and its charts at infinity. -/
namespace ThreeCubesResearch.QC

namespace Pole

variable {K : Type*} [Field K]

def ell (l m : K) : K :=
  (4*l+5)*m^2-(4*l^2+10*l+13)*m+(l-1)^3

def quartic (m u w : K) : K :=
  u^3*w+2*m^2*u^2-18*m*u*w^2-27*m^3*w-27*w^4

def coord (m u w : K) : K := w^3+2*m^3+m*u*w

def firstChart (t h : K) : K := h+2-18*t^3*h^2-27*t^3*h-27*t^6*h^4

def secondChart (t h : K) : K := 2-27*h+t^3*h-18*t^3*h^2-27*t^6*h^4

set_option maxHeartbeats 650000

theorem scaled {n z g : K} (hn : n ≠ 0) :
    delta n z g = n^3*ell (z^3/n) (g^3/n) := by
  unfold delta ell
  field_simp

theorem elliptic (l m : K) :
    (2*(4*l+5)*m-(4*l^2+10*l+13))^2 - 4*(4*l+5)*ell l m =
      27*(4*l^3+8*l^2+8*l+7) := by
  unfold ell
  ring

theorem opposite (m : K) : ell (-1) m = (m-8)*(m+1) := by
  unfold ell
  ring

theorem quartic_eq (m u : K) :
    ell (coord m u 1) (m^3) = m^3*quartic m u 1 := by
  unfold ell quartic coord
  ring

theorem charts (t h : K) :
    quartic t 1 (t^2*h) = t^2*firstChart t h ∧
    quartic 1 t (t^2*h) = t^2*secondChart t h ∧
    coord t 1 (t^2*h) =
      t^3*firstChart t h + t^6*(h^3+18*h^2+27*h+27*t^3*h^4) ∧
    coord 1 t (t^2*h) = 2+t^3*h+t^6*h^3 := by
  unfold quartic firstChart secondChart coord
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem rotate {ω : K} (hw : ω^3=1) (m u : K) :
    quartic (ω*m) (ω^2*u) 1=quartic m u 1 ∧
    coord (ω*m) (ω^2*u) 1=coord m u 1 := by
  unfold quartic coord
  constructor
  · linear_combination ((ω^3+1)*(u^3+2*m^2*u^2)-18*m*u-27*m^3)*hw
  linear_combination (2*m^3+m*u)*hw

#print axioms scaled
#print axioms elliptic
#print axioms opposite
#print axioms quartic_eq
#print axioms charts
#print axioms rotate

end Pole

end ThreeCubesResearch.QC
