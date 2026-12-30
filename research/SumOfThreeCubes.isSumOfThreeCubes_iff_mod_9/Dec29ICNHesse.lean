import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A parametrization of two diagonal marks, from a circulant determinant. -/

namespace ThreeCubesResearch.ICN.Hesse

variable {R : Type*} [CommRing R]

def norm (a b : R) := a^2-a*b+b^2
def X (n a b c : R) := n*(norm a b)^2+(2*a-b)*c^3
def Y (n a b c : R) := n*(norm a b)^2-(a-2*b)*c^3
def Z (n a b c : R) := n*(norm a b)^2-(a+b)*c^3
def A (n a b c : R) := c*(n*(norm a b)*(a-2*b)-c^3)
def B (n a b c : R) := c*(n*(norm a b)*(a+b)-c^3)
def M (n a b c : R) := n*(Z n a b c)^3-(A n a b c)^3

set_option maxHeartbeats 1500000

theorem hesse (n a b c : R) :
    let x := X n a b c
    let y := Y n a b c
    let z := Z n a b c
    x^3+y^3+z^3-3*x*y*z = n*(3*norm a b*c^2)^3 := by
  dsimp only
  unfold X Y Z norm
  ring

theorem minor (n a b c : R) :
    X n a b c*Z n a b c-(Y n a b c)^2 = 3*norm a b*c^2*A n a b c ∧
    X n a b c*Y n a b c-(Z n a b c)^2 = 3*norm a b*c^2*B n a b c := by
  unfold X Y Z A B norm
  constructor <;> ring

theorem marks (n a b c : R) :
    (A n a b c)^3 + M n a b c = n*(Z n a b c)^3 ∧
    (B n a b c)^3 + M n a b c = n*(Y n a b c)^3 := by
  unfold M
  constructor
  · ring
  · unfold Y Z A B norm
    ring

theorem eisenstein (n a b c : R) :
    let u := A n a b c*Y n a b c
    let v := B n a b c*Z n a b c
    u^2+u*v+v^2 = 3*norm a b*c^2*M n a b c := by
  dsimp only
  unfold M A B Z Y norm
  ring

theorem recover_shape (n a b c : R) :
    Y n a b c - Z n a b c = 3*b*c^3 ∧
    B n a b c - A n a b c = 3*n*norm a b*b*c ∧
    (B n a b c-A n a b c)*c^2 =
      n*norm a b*(Y n a b c-Z n a b c) := by
  unfold Y Z A B
  refine ⟨?_,?_,?_⟩ <;> ring

theorem zero_second (n a c : R) :
    Y n a 0 c = a*(n*a^3-c^3) ∧
    Z n a 0 c = a*(n*a^3-c^3) ∧
    M n a 0 c = (n*a^3-c^3)^4 := by
  unfold M Y Z A norm
  refine ⟨?_,?_,?_⟩ <;> ring

#print axioms hesse
#print axioms minor
#print axioms marks
#print axioms eisenstein
#print axioms recover_shape
#print axioms zero_second

end ThreeCubesResearch.ICN.Hesse
