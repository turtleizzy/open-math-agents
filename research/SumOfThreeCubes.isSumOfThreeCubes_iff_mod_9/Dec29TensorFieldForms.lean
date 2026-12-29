import Mathlib

/-! The three determinant forms and the two universal companion forms. -/
namespace ThreeCubesResearch.TensorField

variable {R : Type*} [CommRing R]

def form (a b c : R) := a^2*b-3*b^2*c-3*c^2*a-6*a*b*c

theorem universal (n : ℤ) : form 1 n 0=n := by simp [form]

def det (a b c d e f g h i : R) := a*e*i+b*f*g+c*d*h-c*e*g-b*d*i-a*f*h

theorem target (x y z : R) :
    det (x+z) (2*y) (-y) (-y) (z-y) (y-x) (-y) x (z-x+y)=x^3+y^3+z^3 := by
  unfold det
  ring

def left (x y z : R) :=
  det x (2*y-z) x (-z) (-x-y+z) y (y-z) (-x+z) z
def right (x y z : R) :=
  det x (-y-z) x z (2*x-y) y (-y-z) (-x+y+z) z

theorem first (a b c : R) : left (a+b) (b+c) (b+2*c) = form a b c := by
  unfold left det form
  ring

theorem second (a b c : R) : right (a-b) (-b-c) (2*b+c) = form c a (-b) := by
  unfold right det form
  ring

theorem both (n : ℤ) : left (1+n) n n=n ∧ right n (-1) 1=n := by
  constructor
  · simpa [form] using first 1 n 0
  simpa [form] using second n 0 1

#print axioms universal
#print axioms target
#print axioms first
#print axioms second
#print axioms both

end ThreeCubesResearch.TensorField
