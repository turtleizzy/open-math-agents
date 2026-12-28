import Dec27GESeparated

/-! An integral angle of Eisenstein norm 21, complementary to the first
separated norm at levels of dyadic valuation two. -/

namespace ThreeCubesResearch.Dec27GE.Angle

variable {R : Type*} [CommRing R]

def F (a t u v : R) : R :=
  (a*(u^2-u*v+v^2))^3 +
    2*(a+10*t)*((t*(u^3+81*v^3)-2*a*u*(u^2+3*u*v-3*v^2))^2 +
      27*(v*(10*t*v^2+a*u*(v-u)))^2)

def x (a t u v : R) : R := a*(9*u^2-7*u*v+v^2)-4*t*(u^2-6*u*v+21*v^2)
def y (a t u v : R) : R := a*(-9*u^2+8*u*v+v^2)+5*t*(u^2-3*u*v+21*v^2)
def z (a t u v : R) : R := a*(3*u^2-4*u*v+v^2)-t*(u^2+9*u*v+21*v^2)

theorem coordinates (a t u v : R) :
    x a t u v+y a t u v+z a t u v=3*a*(u^2-u*v+v^2) := by
  unfold x y z
  ring

theorem expand (a t u v : R) :
    x a t u v ^ 3+y a t u v ^ 3+z a t u v ^ 3=3*F a t u v := by
  unfold x y z F
  ring

theorem lift {m a t u v : ℤ} (h : F a t u v=m) :
    ∃ X Y Z : ℤ, X^3+Y^3+Z^3=3*m :=
  ⟨_,_,_,(expand a t u v).trans (by rw [h])⟩

theorem incidence (a t u v : R) :
    let X := x a t u v
    let Y := y a t u v
    let Z := z a t u v
    (Y+Z)*(u+6*v)^3+(Z+X)*(u+3*v)^3+(X+Y)*(u-9*v)^3 =
      6*a*(u^2-u*v+v^2)*(u+6*v)*(u+3*v)*(u-9*v) := by
  dsimp [x,y,z]
  ring

theorem homogeneous (a t u v h : R) :
    F (h*a) (h*t) u v=h^3*F a t u v := by
  unfold F
  ring

theorem diagonal (b c : R) :
    F (b+64*c) (3*c) 1 1=9*(b^3+827584*c^3) := by
  unfold F
  ring

theorem small (a t : R) :
    F a t 1 0=9*a^3+72*a^2*t-78*a*t^2+20*t^3 := by
  unfold F
  ring

theorem sextic (u : R) :
    F 0 1 u 1=20*(u^2-6*u+21)*(u^2-3*u+21)*(u^2+9*u+21) := by
  unfold F
  ring

#print axioms lift
#print axioms incidence
#print axioms diagonal
#print axioms sextic

end ThreeCubesResearch.Dec27GE.Angle
