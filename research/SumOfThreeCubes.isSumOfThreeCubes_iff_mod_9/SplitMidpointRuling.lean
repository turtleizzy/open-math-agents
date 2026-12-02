import MidpointUniversalLocal

/-! A split midpoint quadric on the plane of cyclic differences. -/
namespace ThreeCubesResearch.SplitMidpointRuling
open MidpointPrimeDirections MidpointSquarefreePencil

theorem cube_sum {K : Type*} [CommRing K] (a b : K) :
    cubes a b (-a-b)=3*a*b*(-a-b) := by dsimp [cubes];ring

theorem cyclic_plane {K : Type*} [CommRing K] (a b u h : K) :
    quad a b (-a-b) ![u,u+h*a,u+h*(a+b),h]=0 ∧
    (u+h*(a+b))+h*(-a-b)=u := by
  dsimp [quad,cubes];constructor <;> ring

theorem denominator {K : Type*} [Field K] (a b c x y z h : K)
    (three : (3:K)≠0) (hn : a*b*c≠0) (hc : c= -a-b) :
    -3*(a^2*x+b^2*y+c^2*z)/cubes a b c-h=
      -(a^2*x+b^2*y+c^2*z)/(a*b*c)-h := by
  subst c; rw [cube_sum]
  have hf : 3*a*b*(-a-b)≠0 := by
    have : (3:K)*(a*b*(-a-b))≠0 := mul_ne_zero three hn
    convert this using 1
    ring
  field_simp

def dual {K : Type*} [CommRing K] (a b c l m n : K) :=
  b*c*l^2+a*c*m^2+a*b*n^2+(a*l+b*m+c*n)^2

theorem rational_flex {K : Type*} [CommRing K] (a b : K) :
    dual a b (-a-b) 1 1 0=0 := by dsimp [dual];ring

theorem other_flex {K : Type*} [CommRing K] (a b w : K)
    (omega : w^2+w+1=0) :
    dual a b (-a-b) 1 w 0=(2*(a^2-b^2))+(a^2+3*a*b-b^2)*w := by
  dsimp [dual]
  linear_combination (b^2-a^2-a*b)*omega

theorem independent_coefficients {K : Type*} [Field K] (a b : K)
    (ha : a≠0) (hb : b≠0) (six : (6:K)≠0) :
    ¬(2*(a^2-b^2)=0 ∧ a^2+3*a*b-b^2=0) := by
  rintro ⟨h,j⟩
  apply (mul_ne_zero (mul_ne_zero six ha) hb)
  linear_combination 2*j-h

theorem explicit_ruling {K : Type*} [CommRing K] (x y : K) :
    let value := (-2*x+9*y)^3+126*y^3
    cubes x (-x+8*y) (-2*x+7*y)=value ∧
    cubes (-2*x+17*y) (-4*x+25*y) (4*x-27*y)=value ∧
    cubes y (-2*x+9*y) (5*y)=value := by
  dsimp [cubes]
  constructor
  · ring
  constructor <;> ring

theorem exact_127 (u v : ℤ) :
    let x := 4*u+127*v
    let G := u^3-6*u^2*v+1524*u*v^2-129032*v^3
    cubes x (-x+8*u) (-2*x+7*u)=127*G ∧
    cubes (-2*x+17*u) (-4*x+25*u) (4*x-27*u)=127*G ∧
    cubes u (-2*x+9*u) (5*u)=127*G := by
  dsimp [cubes]
  constructor
  · ring
  constructor <;> ring

example : cubes (4:ℤ) 4 (-1)=127 ∧ cubes (9:ℤ) 9 (-11)=127 ∧
    cubes (1:ℤ) 1 5=127 := by decide

#print axioms cyclic_plane
#print axioms denominator
#print axioms rational_flex
#print axioms other_flex
#print axioms independent_coefficients
#print axioms explicit_ruling
#print axioms exact_127
end ThreeCubesResearch.SplitMidpointRuling
