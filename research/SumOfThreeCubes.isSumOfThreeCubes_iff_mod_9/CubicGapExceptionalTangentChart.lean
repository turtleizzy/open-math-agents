import CubicGapExceptionalNodalChord

/-! An integral diagonal-node chart for the tangent plane of any ordinary
center, including its actual homogeneous surface coordinates. -/
namespace ThreeCubesResearch.CubicGapExceptionalTangentChart
open CubicPath CubicGapExceptionalContraction CubicGapExceptionalNodalChord TangentPencil
variable {K : Type*} [CommRing K]

def O (x y z e : K) : Point K := ![x,y,z,e]
def U (x z : K) : Point K := ![z^2,0,-x^2,0]
def V (y z : K) : Point K := ![0,z^2,-y^2,0]
def q₁ (x z : K) := x*z^4+z*x^4
def q₂ (y z : K) := y*z^4+z*y^4
def cross (x y z : K) := z*x^2*y^2
def J (x y z : K) : Point K := lin (-(cross x y z)) (q₁ x z) (U x z) (V y z)
def twist (x y z : K) := (cross x y z)^2-q₁ x z*q₂ y z

theorem discriminant (x y z : K) : twist x y z= -x*y*z^5*(x^3+y^3+z^3) := by
  dsimp [twist,cross,q₁,q₂]; ring

theorem diagonal (n x y z e s t : K) :
    mix n (lin s t (U x z) (J x y z)) (O x y z e)=q₁ x z*(s^2-twist x y z*t^2) := by
  dsimp [mix,lin,O,U,J,V,q₁,q₂,twist,cross]; ring

theorem tangent (n x y z e s t : K) : mix n (O x y z e) (lin s t (U x z) (J x y z))=0 := by
  dsimp [mix,lin,O,U,J,V]; ring

theorem binary (n : K) (A B : Point K) (s t : K) :
    surface n (lin s t A B) = cubic (surface n A) (3*mix n A B) (3*mix n B A) (surface n B) s t := by
  dsimp [surface,lin,cubic,mix]; ring

def chart (n x y z e s t : K) :=
  point (surface n (U x z)) (3*mix n (U x z) (J x y z)) (3*mix n (J x y z) (U x z))
    (surface n (J x y z)) (twist x y z) (O x y z e)
    (scale (-3*q₁ x z) (U x z)) (scale (-3*q₁ x z) (J x y z)) s t

theorem represents (n x y z e s t : K) :
    chart n x y z e s t=third n (O x y z e) (lin s t (U x z) (J x y z)) := by
  funext i
  change _ = surface n (lin s t (U x z) (J x y z))*O x y z e i-
    3*mix n (lin s t (U x z) (J x y z)) (O x y z e)*lin s t (U x z) (J x y z) i
  rw [binary,diagonal]
  dsimp only [chart,point,scale,lin,CubicGapExceptionalNodalChord.norm]; ring

theorem on_surface {n x y z e : K} (on : x^3+y^3+z^3=n*e^3) (s t : K) :
    On n (chart n x y z e s t) := by
  rw [represents]; exact third_on on (tangent ..)

theorem denominator (n x y z e s t : K) :
    chart n x y z e s t 3=e*surface n (lin s t (U x z) (J x y z)) := by
  rw [represents]; dsimp [third,O,lin,U,J,V]; ring

theorem leading (n x z : K) : surface n (U x z)=z^6-x^6 := by dsimp [surface,U]; ring

#print axioms represents
#print axioms on_surface
#print axioms denominator
end ThreeCubesResearch.CubicGapExceptionalTangentChart
