import Dec27IDReciprocal

/-! The product of three cubic elements from collinear sections
and a common vector for their three congruence lattices. -/
namespace ThreeCubesResearch.ID.Reciprocal

variable {R : Type} [CommRing R]

def D (s z : R) := s^2+3*z^2
def W (s z : R) := s^2-2*s*z+3*z^2
def C (s z : R) := 2*s^3-s^2*z+6*z^3
def row (s z x : R) := s^2*(x-2*z)+3*z^2*(s-z)
def joint (x y z : R) := A (x+y) z+(x+y)*z*(x-2*y)

theorem chord {s z n h t : R} (hn : n-z^3=s*h) (ht : t^3=n) :
    4*(s+z-t)*(W s z-s*t)*(A s z-3*z^2*t) =
    (C s z-2*D s z*t)^2-3*s^2*z^2*(4*h-s^2) := by
  unfold W A C D
  linear_combination -12*s*z^2*ht-12*s*z^2*hn

theorem congruence (x y z : R) :
    let s := x+y
    let a := joint x y z
    D s z*(s+z)-a=3*s*z*(y+z) ∧
    s*a-D s z*W s z=3*z*row s z x ∧
    D s z*A s z-3*z^2*a=s*F s z y := by
  dsimp [joint,D,W,A,F,row]
  refine ⟨?_,?_,?_⟩ <;> ring

theorem norm (x y z : R) :
    let s := x+y
    joint x y z^3-(x^3+y^3+z^3)*D s z^3 =
      3*s*(y+z)*row s z x*F s z y := by
  dsimp [joint,D,W,A,F,row]
  ring

theorem dual (x y z : R) :
    joint x y z=3*(x^3+y^3+z^3)-(x+y)*(x-2*y)*(2*x-y-z) := by
  unfold joint A
  ring

#print axioms chord
#print axioms congruence
#print axioms norm
#print axioms dual

end ThreeCubesResearch.ID.Reciprocal
