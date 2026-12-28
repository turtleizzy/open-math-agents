import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exceptional rational section in the split model with a fixed linear factor. -/
namespace ThreeCubesResearch.Dec27GE.Exceptional

variable {K : Type*}

def H [CommRing K] (s : K) := s^2+6*s+3
def F [CommRing K] (s : K) := s*(s+6)*(s^4+12*s^3+45*s^2+90*s+27)
def G [CommRing K] (s : K) := (2*s^3+18*s^2+36*s+9)*
  (s^6+18*s^5+117*s^4+252*s^3-81*s^2+162*s+81)

set_option maxHeartbeats 800000 in
theorem exceptional_identity [CommRing K] (s : K) :
    3*G s^2=12*F s^3+729*H s^6*(3-4*s^3-24*s^2) := by
  unfold F G H
  ring

theorem conjugate [CommRing K] (s b : K) (h : 3*b^3= -1) :
    3*(-2*s-9+12*b-(6*s+18)*b^2)^2 =
      12*(2-(s+3)*b+3*b^2)^3-4*s^3-24*s^2+3 := by
  have e : 1+3*b^3=0 := by rw [h]; ring
  linear_combination
    (-108*b^3+(108*s+324)*b^2+(-216)*b+
      (4*s^3+36*s^2+108*s+144))*e

variable [Field K] [CharZero K]

def X (s : K) := F s/(9*H s^2)
def Y (s : K) := -G s/(27*H s^3)

theorem exceptional_section (s : K) (h : H s≠0) :
    Y s^2=4*X s^3-4/3*s^3-8*s^2+1 := by
  unfold X Y
  field_simp
  linear_combination 729*(exceptional_identity s)

theorem split_transfer {s A b a x y : K} (ha : A*s=1)
    (h : y^2=4*x^3+4*b*s^3+4*a*s^2+1) :
    (-A*x)^3 + A*(A*(y-1)/2)*(A+A*(y-1)/2) = b+a*A := by
  linear_combination (A^3/4)*h +
    (b*((A*s)^2+A*s+1)+a*A*(A*s+1))*ha

theorem split_section (m r : K)
    (u : K) (hu : 6*r^2*u= -(3*m+r^3)) (hn : u≠0)
    (h : H (r/u)≠0) :
    ∃ C B : K, C^3+u*B*(u+B)=m := by
  have e : Y (r/u)^2=4*X (r/u)^3+4*(-r^3/3)*(1/u)^3+4*(-2*r^2)*(1/u)^2+1 := by
    rw [exceptional_section _ h]
    ring
  have h₁ := split_transfer (show u*(1/u)=1 by field_simp) e
  refine ⟨_,_,h₁.trans ?_⟩
  linear_combination -hu/3

end ThreeCubesResearch.Dec27GE.Exceptional
#print axioms ThreeCubesResearch.Dec27GE.Exceptional.exceptional_identity
#print axioms ThreeCubesResearch.Dec27GE.Exceptional.conjugate
#print axioms ThreeCubesResearch.Dec27GE.Exceptional.exceptional_section
#print axioms ThreeCubesResearch.Dec27GE.Exceptional.split_transfer
#print axioms ThreeCubesResearch.Dec27GE.Exceptional.split_section
