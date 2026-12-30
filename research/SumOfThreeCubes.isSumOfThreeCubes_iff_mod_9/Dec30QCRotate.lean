import Dec29AGIQuintic
import Mathlib.Tactic.LinearCombination

/-! The rotated secant of Dec26GURotateSecant in the quintic norm chart.
The common factor four has been removed from the four coordinate polynomials. -/
namespace ThreeCubesResearch.QC

namespace Rotate

open AGI.Quintic

variable {R : Type*} [CommRing R]

set_option maxHeartbeats 1200000

def p (x t : R) :=
  (t+2*x+1)*(2*t^4 + 8*t^3*x + 8*t^3 + 8*t^2*x^2 - 30*t^2*x +
    12*t^2 - 11*t*x^2 - 30*t*x + 8*t + 8*x^2 + 8*x + 2)

def l (x t : R) := (t+1)^3 + x*(13*t^2-10*t+4) + x^2*(4-5*t)
def g (x t : R) := -(t+1)^3 + x*(-4*t^2+10*t-13) + x^2*(5-4*t)
def axis (x t : R) := 243*x^2*t*(1-t)

def left (y t : R) := axis (y^3) t + p (y^3) t
def right (y t : R) := axis (y^3) t - p (y^3) t
def third (y t : R) := -18*y^2*t*g (y^3) t
def den (y t : R) := 18*y^2*l (y^3) t

def inputs (op : R → R → R → R → R → R → R → R) (x t : R) :=
  op (2+4*x-7*t) (1+2*x+t) (4*x-7+2*t) (3*t) (3*(t-1)) (-3) t

theorem formulas (x t : R) :
    inputs W1 x t = inputs W0 x t ∧
    inputs W0 x t - t*inputs W2 x t = 4*l x t ∧
    inputs W2 x t - inputs W0 x t = 4*g x t ∧
    inputs T x t = 108*x^2*t*(1-t) ∧
    inputs P x t = 4*p x t := by
  unfold inputs W1 W0 W2 T P l g p
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem norm_eq (x t : R) :
    4*(l x t^3+t^2*g x t^3) =
      (1-t)*(p x t^2 + 19683*x^4*t^2*(1-t)^2) := by
  unfold l g p
  ring

theorem identity (y t : R) :
    left y t^3+right y t^3+third y t^3 = t*den y t^3 := by
  unfold left right third den axis
  linear_combination -1458*y^6*t*(norm_eq (y^3) t)

theorem pair (y t : R) :
    left y t + right y t = 486*y^6*t*(1-t) := by
  unfold left right axis
  ring

theorem linear (y t : R) :
    3*y*(third y t-t*den y t) =
      (t+1-y^3)*(left y t+right y t) := by
  rw [pair]
  unfold third den l g
  ring

#print axioms formulas
#print axioms norm_eq
#print axioms identity
#print axioms pair
#print axioms linear

end Rotate

end ThreeCubesResearch.QC
