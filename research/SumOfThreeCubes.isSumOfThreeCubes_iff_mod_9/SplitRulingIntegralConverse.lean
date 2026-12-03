import SplitMidpointRuling

/-! Projected cyclic and transverse lines through an integral cyclic mark. -/
namespace ThreeCubesResearch.SplitRulingIntegralConverse
open MidpointPrimeDirections MidpointSquarefreePencil

variable {K : Type*} [CommRing K]

def conic (x y z : K) := x^2+x*y+x*z-y^2-y*z-z^2

def coeff (x y z : K) :=
  -x^2*y-x^2*z-x*y^2+x*z^2+y^3+z^3

def transverse (x y z X Y Z : K) :=
  coeff x y z*X+coeff y z x*Y+coeff z x y*Z

def cyclic (x y z X Y Z : K) := (z-y)*X+(x-z)*Y+(y-x)*Z

def stepCoeff (x y z : K) :=
  (y-x)^2*x+(z-y)^2*y+(x-z)^2*z+2*(y-x)*(z-y)*(x-z)

def tangentCoeff (x y z X Y Z : K) :=
  (x^2-y^2)*X+(y^2-z^2)*Y+(z^2-x^2)*Z

theorem marked (x y z : K) :
    quad (y-x) (z-y) (x-z) ![x,y,z,1] = 0 ∧
    transverse x y z x y z=0 ∧ cyclic x y z x y z=0 := by
  refine ⟨?_,?_,?_⟩ <;> dsimp [quad,cubes,transverse,coeff,cyclic] <;> ring

theorem tangent_plane (x y z X Y Z h : K) :
    polar (y-x) (z-y) (x-z) ![x,y,z,1] ![X,Y,Z,h] =
      3*(stepCoeff x y z*h-tangentCoeff x y z X Y Z) := by
  dsimp [polar,quad,cubes,Pi.add_apply,stepCoeff,tangentCoeff]; ring

set_option maxHeartbeats 3000000 in
theorem tangent_lines (x y z X Y Z : K) :
    let d:=stepCoeff x y z
    let e:=tangentCoeff x y z X Y Z
    quad (y-x) (z-y) (x-z) ![d*X,d*Y,d*Z,e] =
      -3*(x-y)*(x-z)*(y-z)*cyclic x y z X Y Z*transverse x y z X Y Z := by
  dsimp [quad,cubes,stepCoeff,tangentCoeff,cyclic,transverse,coeff]; ring

theorem flex (x y z : K) :
    transverse x y z 1 (-1) 0= -(x+y)*conic x y z ∧
    cyclic x y z 1 (-1) 0= -(x+y-2*z) := by
  dsimp [transverse,cyclic,coeff,conic]; constructor <;> ring

theorem order_swap (x y z : K) :
    transverse x y z 0 1 (-1)=transverse y z x 1 (-1) 0 ∧
    transverse x y z (-1) 0 1=transverse z x y 1 (-1) 0 := by
  dsimp [transverse]; constructor <;> ring

theorem arithmetic_progression (t s : K) :
    conic (t-s) t (t+s) = -s*(s+6*t) ∧
    conic t (t+s) (t-s) = -s^2 ∧
    conic (t+s) (t-s) t = -s*(s-6*t) := by
  refine ⟨?_,?_,?_⟩ <;> dsimp [conic] <;> ring

theorem exceptional_progression (t : ℤ) :
    cubes (-5*t) t (7*t)=219*t^3 ∧
    cubes (-8042*t) (-4340*t) (8443*t)=219*t^3 ∧
    conic (-8042*t) (-4340*t) (8443*t) = -21799791*t^2 ∧
    conic (-4340*t) (8443*t) (-8042*t) = -50964147*t^2 ∧
    conic (8443*t) (-8042*t) (-4340*t) = -151668621*t^2 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> dsimp [cubes,conic] <;> ring

def first (u v : K) := -(u^2+u*v+v^2)
def second (u v : K) := u^2+u*v-v^2
def third (u v : K) := -u^2+u*v+v^2
def sextic (u v : K) :=
  -u^6+3*u^5*v-6*u^4*v^2-17*u^3*v^3-6*u^2*v^4+3*u*v^5-v^6

theorem conic_parameter (u v : K) :
    conic (first u v) (second u v) (third u v) = 0 ∧
    cubes (first u v) (second u v) (third u v) = sextic u v := by
  dsimp [conic,cubes,first,second,third,sextic]; constructor <;> ring

theorem conic_inverse (x y z : K) (h : conic x y z=0) :
    let u:=y-x
    let v:=z-x
    first u v=2*(u+v)*x ∧ second u v=2*(u+v)*y ∧
      third u v=2*(u+v)*z := by
  dsimp [conic] at h
  dsimp [first,second,third]
  refine ⟨?_,?_,?_⟩ <;> linear_combination h

theorem pure_cubic_norm (u v : K) :
    -sextic u v = (u^2-u*v+v^2)^3+24*(u*v)^3 := by
  dsimp [sextic]; ring

theorem quadratic_discriminant (a : K) (h : a^3=3) :
    3*((2*a-1)^2-4) = -(2*a^2-3)^2 := by
  linear_combination 4*a*h

theorem double_root_prime (a : K) (h : a^3=3) (j : 2*a^2-3=0) :
    (15:K)=0 := by
  linear_combination (-4*a-8)*h+(2*a^2+4*a+3)*j

theorem definite (u v : K) :
    let a:=u+v
    let b:=u-v
    (-64:K)*sextic u v =
      a^2*((5*a^2-7*b^2)^2+7*a^2*b^2+50*b^4)+3*b^6 := by
  dsimp [sextic]; ring

theorem residue_seven : ∀ a b : ZMod 7,
    (sextic a b=0 → a=0 ∧ b=0) ∧
    ((2:ZMod 7)*a^3+b^3=0 → a=0 ∧ b=0) := by
  unfold sextic
  decide

#print axioms marked
#print axioms tangent_plane
#print axioms tangent_lines
#print axioms flex
#print axioms order_swap
#print axioms arithmetic_progression
#print axioms exceptional_progression
#print axioms conic_parameter
#print axioms conic_inverse
#print axioms pure_cubic_norm
#print axioms quadratic_discriminant
#print axioms double_root_prime
#print axioms definite
#print axioms residue_seven

end ThreeCubesResearch.SplitRulingIntegralConverse
