import Mathlib

/-! The cubic polynomial row with a quadratic Eisenstein coefficient error. -/
namespace ThreeCubesResearch.IDCubic

theorem hesse (k l h t : ℤ) :
    (k+h)^3-(k-l-t)*((k+t)^2-(k+t)*(t-l)+(t-l)^2) =
    h^3+3*h^2*k+3*h*k^2+3*k*l*t+l^3+t^3 := by ring

def A (n r g h : ℤ) := r^3+n*g^3+n^2*h^3+6*n*r*g*h
def B (n r g h : ℤ) := r^2*g+n*r*h^2+n*g^2*h
def C (n r g h : ℤ) := r^2*h+r*g^2+n*g*h^2
def D (n r g h : ℤ) := r^3+n*g^3+n^2*h^3-3*n*r*g*h
def E (n r g h : ℤ) := r^2-n*g*h
def W (n g h : ℤ) := g^3-n*h^3
def I (n r g : ℤ) := r^3-n*g^3
def J (n r h : ℤ) := r^3-n^2*h^3
def K (n r g h : ℤ) := g^2*r+n*g*h^2-2*h*r^2
def U (n r g h : ℤ) := A n r g h*C n r g h-3*B n r g h^2

theorem product (n r g h : ℤ) :
    n*C n r g h^3-B n r g h^3 = -(W n g h)*I n r g*J n r h := by
  unfold C B W I J
  ring

theorem plane (n r g h : ℤ) :
    g*C n r g h-h*B n r g h=r*W n g h ∧
    r*C n r g h-g*B n r g h=h*I n r g ∧
    r*B n r g h-n*h*C n r g h=g*J n r h := by
  unfold C B W I J
  constructor
  · ring
  constructor <;> ring

theorem constant (n r g h : ℤ) :
    C n r g h*E n r g h^3+r^3*U n r g h =
    -(I n r g*J n r h*K n r g h) := by
  unfold U A B C E I J K
  ring

theorem norm (n r g h : ℤ) :
    r*(C n r g h*D n r g h-U n r g h)-3*E n r g h^2*C n r g h =
    -3*h*I n r g*J n r h := by
  unfold U A B C D E I J
  ring

section
variable {i j w c u e d b r h k t s : ℤ}

def quad (i j r h e c d u q : ℤ) :=
  i*j*q^2+r*e*(c*d+2*u)*q+3*r*e^2*u*h

theorem eliminate (hij : i*j≠0) (hu : c*b=u)
    (hn : r*(c*d-u)-3*e^2*c= -3*h*i*j)
    (ht : r*t*(t+d+2*b)=b*(r*(d-b)-3*e^2))
    (hs : i*j*(w*s+k)=r*e*c*t) :
    quad i j r h e c d u (w*s+k)=0 := by
  have ht' : r*c*t*(t+d+2*b) = -3*b*h*i*j := by
    rw [←hu] at hn
    linear_combination c*ht+b*hn
  unfold quad
  rw [←hu]
  apply mul_left_cancel₀ hij
  linear_combination
    (i*j*(w*s+k)+r*e*c*t+r*e*c*(d+2*b))*hs+r*e^2*c*ht'

end

#print axioms hesse
#print axioms product
#print axioms plane
#print axioms constant
#print axioms norm
#print axioms eliminate
end ThreeCubesResearch.IDCubic
