import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

namespace ThreeCubesResearch.FixedPencilSquareclassConics

def cubic {R : Type*} [CommRing R] (a b c d x y : R) := a*x^3+b*x^2*y+c*x*y^2+d*y^3

/-- Determinant of multiplication by a*x−θ*y in the monic power basis. -/
theorem norm_formula {R : Type*} [CommRing R] (a b c d x y : R) :
    (a*x)*((a*x)*(a*x+b*y)+(a*c)*y^2)+(a^2*d)*y^3 =
    a^2*cubic a b c d x y := by unfold cubic; ring

theorem primitive_rescaling {R : Type*} [CommRing R] (a b c d h x y : R) :
    cubic a b c d (h*x) (h*y)=h^3*cubic a b c d x y := by unfold cubic; ring

def X {R : Type*} [CommRing R] (r s : R) := r^4-504*r*s^3
def Y {R : Type*} [CommRing R] (r s : R) := -4*r^3*s-252*s^4
def G {R : Type*} [CommRing R] (r s : R) := r^6+1260*r^3*s^3-31752*s^6

theorem pure_square {R : Type*} [CommRing R] (θ r s : R) (h : θ^3=63) :
    (r^2+2*r*s*θ-2*s^2*θ^2)^2=X r s-θ*Y r s := by
  unfold X Y
  linear_combination (4*s^4*θ-8*r*s^3)*h

theorem cusp_norm {R : Type*} [CommRing R] (r s : R) :
    (X r s)^3-63*(Y r s)^3=(G r s)^2 := by unfold X Y G; ring

def content (x y : ℤ) := Nat.gcd (Int.gcd (x^3+153*y^3) (2*x^3-180*y^3))
  (Int.gcd (-54*x*y^2) (x^3-63*y^3))

def denom (x y : ℤ) := (x^3-63*y^3).natAbs / content x y

theorem square_at_three_one :
    Int.gcd (X (3:ℤ) 1) (Y 3 1)=9 ∧ X (3:ℤ) 1/9= -159 ∧ Y (3:ℤ) 1/9= -40 ∧
    content (-159) (-40)=9 ∧ denom (-159) (-40)=37^2 := by decide

theorem odd_normalization :
    Int.gcd (X (0:ℤ) 1) (Y 0 1)=252 ∧ content 0 (-1)=9 ∧ denom 0 (-1)=7 := by decide

theorem coordinate_content_changes_square :
    ((-1:ℤ)^3-63*1^3).natAbs=8^2 ∧ content (-1) 1=2 ∧ denom (-1) 1=32 := by decide

theorem no_thirteen :
    ∀ x y : ZMod 13, x^3-63*y^3=0 → x=0 ∧ y=0 := by decide

/-- The binary discriminant after clearing the difference of the other two embeddings. -/
theorem restricted_discriminant {R : Type*} [CommRing R] (i j k u v : R) :
    let A:=u*(j-i)
    let B:= -v*(k-i)
    (2*(A*j+B*k))^2-4*(A+B)*(A*j^2+B*k^2) =
      4*u*v*(i-j)*(i-k)*(j-k)^2 := by
  dsimp only
  ring

end ThreeCubesResearch.FixedPencilSquareclassConics

#print axioms ThreeCubesResearch.FixedPencilSquareclassConics.norm_formula
#print axioms ThreeCubesResearch.FixedPencilSquareclassConics.primitive_rescaling
#print axioms ThreeCubesResearch.FixedPencilSquareclassConics.pure_square
#print axioms ThreeCubesResearch.FixedPencilSquareclassConics.cusp_norm
#print axioms ThreeCubesResearch.FixedPencilSquareclassConics.square_at_three_one
#print axioms ThreeCubesResearch.FixedPencilSquareclassConics.odd_normalization
#print axioms ThreeCubesResearch.FixedPencilSquareclassConics.coordinate_content_changes_square
#print axioms ThreeCubesResearch.FixedPencilSquareclassConics.no_thirteen

#print axioms ThreeCubesResearch.FixedPencilSquareclassConics.restricted_discriminant
