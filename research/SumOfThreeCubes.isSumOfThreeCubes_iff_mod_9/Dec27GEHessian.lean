import Dec27GETorsors

/-! Pure cubic restrictions of a plane through the origin. -/
namespace ThreeCubesResearch.Dec27GE.Hessian
variable {R : Type*} [CommRing R]

def discr (l m n p : R) :=
  m^2*n^2-4*l*n^3-4*m^3*p-27*l^2*p^2+18*l*m*n*p

def disc (r s : R) := (1+r^3-s^3)^2-4*r^3

theorem factor (r s : R) :
    discr (1-r^3) (-3*r^2*s) (-3*r*s^2) (1-s^3) = -27*disc r s := by
  unfold discr disc
  ring

def L (a : R) := a*(1-a)
def U (a r s x y : R) := a*s^2*x-(1-a)*r^2*y
def V (a r s x y : R) := a*s*y-(1-a)*r*x

variable {r s a b : R} (h : r^3=a*b) (k : s^3=(1-a)*(1-b))

include h k in
theorem square : disc r s=(a-b)^2 := by
  unfold disc
  rw [h,k]
  ring

include h k in
theorem determinant : a^2*s^3-(1-a)^2*r^3=L a*(a-b) := by
  unfold L
  rw [h,k]
  ring

include h k in
theorem diagonal (x y : R) :
    (U a r s x y)^3+L a*(V a r s x y)^3=
       (L a)^2*(a-b)*(x^3+y^3-(r*x+s*y)^3) := by
  have e₁ : a^3*(s^3)^2-L a*(1-a)^3*r^3=(L a)^2*(a-b)*(1-r^3) := by
    rw [h,k]
    unfold L
    ring
  have e₂ : -(1-a)^3*(r^3)^2+L a*a^3*s^3=(L a)^2*(a-b)*(1-s^3) := by
    rw [h,k]
    unfold L
    ring
  unfold L at e₁ e₂
  unfold L U V
  linear_combination x^3*e₁+y^3*e₂-3*a^2*(1-a)*r^2*s*x^2*y*k+
    3*a*(1-a)^2*r*s^2*x*y^2*h

def X (a r s u v : R) := a*s*u+(1-a)*r^2*v
def Y (a r s u v : R) := (1-a)*r*u+a*s^2*v
def Z (a r s u v : R) := -(r*s*u+L a*v)

include h k in
theorem inverse (x y : R) :
    let u := U a r s x y
    let v := V a r s x y
    X a r s u v=L a*(a-b)*x ∧ Y a r s u v=L a*(a-b)*y ∧
    Z a r s u v= -L a*(a-b)*(r*x+s*y) := by
  dsimp only [X,Y,Z,U,V]
  have hd := determinant h k
  constructor
  · linear_combination x*hd
  constructor
  · linear_combination y*hd
  · unfold L
    linear_combination -a*r*x*k+(1-a)*s*y*h

include h k in
theorem direct (u v : R) :
    let x := X a r s u v
    let y := Y a r s u v
    U a r s x y=L a*(a-b)*u ∧ V a r s x y=L a*(a-b)*v ∧
    r*x+s*y+Z a r s u v=0 := by
  dsimp only [X,Y,Z,U,V]
  have hd := determinant h k
  constructor
  · linear_combination u*hd
  constructor
  · linear_combination v*hd
  · unfold L
    linear_combination (1-a)*v*h+a*v*k

end ThreeCubesResearch.Dec27GE.Hessian
#print axioms ThreeCubesResearch.Dec27GE.Hessian.factor
#print axioms ThreeCubesResearch.Dec27GE.Hessian.square
#print axioms ThreeCubesResearch.Dec27GE.Hessian.determinant
#print axioms ThreeCubesResearch.Dec27GE.Hessian.diagonal
#print axioms ThreeCubesResearch.Dec27GE.Hessian.inverse
#print axioms ThreeCubesResearch.Dec27GE.Hessian.direct
