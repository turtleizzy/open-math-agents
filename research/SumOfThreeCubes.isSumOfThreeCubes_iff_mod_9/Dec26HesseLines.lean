import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A family of three triples of linear forms with one prescribed balance
among column products. A second relation involves the three row products. -/

namespace ThreeCubesResearch.Hesse.Lines
variable {R : Type*} [CommRing R]

def B (a c t x y z : R) : R := c*x+a*c*y+t*z
def C (a c t x y z : R) : R := t*c*x+a*c*y+t*z

def colB (a b c t x y z : R) : R := B a c t x y z * B b a t y z x * B c b t z x y
def colC (a b c t x y z : R) : R := C a c t x y z * C b a t y z x * C c b t z x y

def row (a c t x y z : R) : R := x*B a c t x y z*C a c t x y z
def weighted (a b c t x y z : R) : R :=
  b*row a c t x y z+c*row b a t y z x+a*row c b t z x y

theorem relationB (a b c t x y z : R) :
    let u := a*b*c
    colB a b c t x y z = weighted a b c t x y z+(u^2+u-3*u*t+t^3)*x*y*z := by
  simp only [colB,weighted,row,B,C]
  ring

theorem relationC (a b c t x y z : R) :
    let u := a*b*c
    colC a b c t x y z = t*weighted a b c t x y z+(u^2+u*t^3-3*u*t^2+t^3)*x*y*z := by
  simp only [colC,weighted,row,B,C]
  ring

theorem balance (a b c t x y z : R) :
    let u := a*b*c
    t*colB a b c t x y z-colC a b c t x y z=(t-1)*(u-t)*(u-t^2)*x*y*z := by
  dsimp only
  rw [relationB,relationC]
  ring

/-- After writing the rows in terms of two fixed directions, all the
column products are linear in the two row coordinates and xyz. -/
theorem plane {a b c t x y z p q r l m n d e : R}
    (h₁ : row a c t x y z=p*d+l*e) (h₂ : row b a t y z x=q*d+m*e)
    (h₃ : row c b t z x y=r*d+n*e) :
    let u := a*b*c
    let w := (b*p+c*q+a*r)*d+(b*l+c*m+a*n)*e
    colB a b c t x y z = w+(u^2+u-3*u*t+t^3)*x*y*z ∧
    colC a b c t x y z = t*w+(u^2+u*t^3-3*u*t^2+t^3)*x*y*z := by
  dsimp only
  rw [relationB,relationC]
  simp only [weighted,h₁,h₂,h₃]
  constructor <;> ring

#print axioms balance
#print axioms plane
end ThreeCubesResearch.Hesse.Lines
