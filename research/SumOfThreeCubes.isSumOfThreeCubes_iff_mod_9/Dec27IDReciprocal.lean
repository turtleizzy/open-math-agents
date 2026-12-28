import Mathlib

/-! Reciprocal divisor identities for signed three cubes. -/
namespace ThreeCubesResearch.ID.Reciprocal

variable {R : Type} [CommRing R]

def A (s z : R) := s^3+3*z^3
def B (s z : R) := 2*s^4+9*s*z^3
def F (s z x : R) := s^4+9*x*z^3
def M (s z h : R) := s^8+9*s^5*z^3+27*(s^2-h)*z^6
def Q (s z U V e d : R) := U*e^2-B s z*e*d+V*d^2

theorem product (x y z : R) :
    (x+y)*F (x+y) z x*F (x+y) z y =
      A (x+y) z^3-27*(x^3+y^3+z^3)*z^6 := by
  unfold F A
  ring

theorem critical (x y z : R) :
    F (x+y) z x = (x+y)*(y-2*x)^3+9*(x^3+y^3+z^3)*x ∧
    F (x+y) z x = (x+y)*A (x+y) z-3*z^3*(y-2*x) ∧
    3*((z*(y-2*x))^3-(x^3+y^3+z^3)*(x+y)^3) =
      -((x+y)^2+(x+y)*(y-2*x)+(y-2*x)^2)*F (x+y) z x := by
  unfold F A
  refine ⟨?_,?_,?_⟩ <;> ring

theorem level {s z n h : R} (hn : n-z^3=s*h) :
    A s z^3-27*n*z^6=s*M s z h := by
  unfold A M
  linear_combination -27*z^6*hn

theorem discriminant (s z h : R) :
    B s z^2-4*M s z h=27*z^6*(4*h-s^2) := by
  unfold B M
  ring

theorem basis {s z h U V : R} (hu : U*V=M s z h) (m e d : R) :
    Q s z U V e (m*e+9*z^3*d) =
      Q s z U V 1 m*e^2+9*z^3*(2*V*m-B s z)*e*d+81*z^6*V*d^2 ∧
    (2*V*m-B s z)^2-4*V*Q s z U V 1 m=27*z^6*(4*h-s^2) := by
  unfold Q
  constructor
  · ring
  · linear_combination discriminant s z h-4*hu

#print axioms product
#print axioms critical
#print axioms level
#print axioms discriminant
#print axioms basis

end ThreeCubesResearch.ID.Reciprocal
