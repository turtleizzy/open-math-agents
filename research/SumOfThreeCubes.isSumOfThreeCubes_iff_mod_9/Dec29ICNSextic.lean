import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Quadratic parametrization of two diagonal marks with one fixed coordinate. -/

namespace ThreeCubesResearch.ICN.Sextic

variable {R : Type*} [CommRing R]

def D (a b : R) := a^2-a*b+b^2
def s (a b : R) := a^2-b^2
def t (a b : R) := 2*a*b-b^2
def L (a b : R) := s a b + t a b
def T (a b : R) := s a b - 2*t a b
def X (n a b : R) := n*D a b+L a b+T a b
def Y (n a b : R) := n*D a b-T a b
def Z (n a b : R) := n*D a b-L a b
def A (n a b : R) := n*T a b-D a b
def B (n a b : R) := n*L a b-D a b
def F (n a b : R) := n*(Z n a b)^3-(A n a b)^3

set_option maxHeartbeats 1200000

theorem shapes (a b : R) :
    D (s a b) (t a b) = D a b ^2 ∧
    L a b ^2 + L a b*T a b + T a b ^2 = 3*D a b ^2 ∧
    t a b = b*(2*a-b) := by
  unfold D L T s t
  refine ⟨?_,?_,?_⟩ <;> ring

theorem hesse (n a b : R) :
    let x := X n a b
    let y := Y n a b
    let z := Z n a b
    x^3+y^3+z^3-3*x*y*z = n*(3*D a b)^3 := by
  dsimp only
  unfold X Y Z D L T s t
  ring

theorem minor (n a b : R) :
    X n a b*Z n a b-(Y n a b)^2 = 3*D a b*A n a b ∧
    X n a b*Y n a b-(Z n a b)^2 = 3*D a b*B n a b := by
  unfold X Y Z A B D L T s t
  constructor <;> ring

theorem marks (n a b : R) :
    (A n a b)^3 + F n a b = n*(Z n a b)^3 ∧
    (B n a b)^3 + F n a b = n*(Y n a b)^3 := by
  unfold F
  constructor
  · ring
  · unfold Y Z A B D L T s t
    ring

theorem eisenstein (n a b : R) :
    let u := A n a b*Y n a b
    let v := B n a b*Z n a b
    u^2+u*v+v^2 = 3*D a b*F n a b := by
  dsimp only
  unfold F A B Z Y D L T s t
  ring

theorem secant (n a b : R) :
    Y n a b - Z n a b = 3*t a b ∧
    B n a b - A n a b = n*(Y n a b-Z n a b) := by
  unfold Y Z A B L T
  constructor <;> ring

theorem zero_second (n a : R) :
    Y n a 0 = (n-1)*a^2 ∧ Z n a 0 = (n-1)*a^2 ∧
    A n a 0 = (n-1)*a^2 ∧ B n a 0 = (n-1)*a^2 ∧
    F n a 0 = (n-1)^4*a^6 := by
  unfold F Y Z A B D L T s t
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

theorem twice (n a : R) :
    Y n a (2*a) = (n+1)*(3*a^2) ∧ Z n a (2*a) = (n+1)*(3*a^2) ∧
    F n a (2*a) = (n+1)^4*(3*a^2)^3 := by
  unfold F Y Z A D L T s t
  refine ⟨?_,?_,?_⟩ <;> ring

theorem cofactor_discr (q a b : R) :
    let f := (q-1)*(q^3-1)
    let g := q*(-q^3-2)+4*q^3-1
    let j := q*(q^3+2)-q^3+1
    q*Z (q^3) a b-A (q^3) a b = f*a^2+g*a*b+j*b^2 ∧
    g^2-4*f*j = -3*(q-1)^4*(q+1)^4 := by
  dsimp only
  unfold Z A D L T s t
  constructor <;> ring

#print axioms shapes
#print axioms hesse
#print axioms minor
#print axioms marks
#print axioms eisenstein
#print axioms secant
#print axioms zero_second
#print axioms twice
#print axioms cofactor_discr

end ThreeCubesResearch.ICN.Sextic
