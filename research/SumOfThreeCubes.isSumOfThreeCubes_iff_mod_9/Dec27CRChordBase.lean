import Dec27CRSplitLift
import Dec28CubeLocal

/-! A pencil from the two equal mixed terms of the ternary cubic. -/
namespace ThreeCubesResearch.CubicReturn.Chord

variable {s u h n x y c d m R : ℤ}

def center (s u h : ℤ) := 1+u*s*h
def gap (s u h : ℤ) := u-h*center s u h
def mark (s u h : ℤ) := u^2*s+center s u h
def value (s u h : ℤ) :=
  s^3+3*s*gap s u h^2+4*center s u h^3+4-12*mark s u h

/-- The unscaled coefficient of the line parameter is
`(x-R*u, y+R*u, c-R)`, and its base is `n*(u,-u,1)`. -/
structure Frame (s u h n x y c d m R : ℤ) : Prop where
  sum : s=x+y
  diff : d=x-y
  mid : c=center s u h
  gap_eq : d=gap s u h
  common : m=mark s u h
  large : R=x^3+y^3+c^3
  level : n=R+1-3*m

theorem build (he : Even (s+gap s u h)) :
    ∃ n x y c d m R : ℤ, Frame s u h n x y c d m R := by
  obtain ⟨x,hx⟩ := he
  let y := s-x
  let c := center s u h
  let R := x^3+y^3+c^3
  exact ⟨R+1-3*mark s u h,x,y,c,gap s u h,mark s u h,R,
    by unfold y; ring,by unfold y; omega,rfl,rfl,rfl,rfl,rfl⟩

namespace Frame

variable (g : Frame s u h n x y c d m R)
include g

theorem first : u^2*x+u^2*y+c=m := by
  rw [g.common,mark,←g.mid,g.sum]
  ring

theorem second : u*x^2-u*y^2+c^2=m := by
  have e : u*s*(d-u)=c-c^2 := by
    rw [g.gap_eq,gap,g.mid,center]
    ring
  rw [g.diff,g.sum] at e
  linear_combination e+g.first

theorem four : 4*R=s^3+3*s*d^2+4*c^3 := by
  rw [g.large,g.sum,g.diff]
  ring

theorem value_eq : value s u h=4*n := by
  unfold value
  rw [←g.gap_eq,←g.mid,←g.common,g.level]
  linear_combination -g.four

theorem terminal :
    (x+(1-3*m)*u)^3+(y-(1-3*m)*u)^3+(c+(1-3*m))^3=n := by
  let k := 1-3*m
  have e : (x+k*u)^3+(y-k*u)^3+(c+k)^3=
      R+k^3+3*m*k*(1+k) := by
    linear_combination -g.large+3*k*g.second+3*k^2*g.first
  rw [g.level]
  unfold k at e
  linear_combination e

theorem primitive :
    IsCoprime s (c+(1-3*m)) := by
  refine ⟨-2*u*h-3*u^2,-1,?_⟩
  rw [g.common,mark,g.mid,center]
  ring

theorem direction :
    (x-R*u)^3+(y+R*u)^3+(c-R)^3= -n*R*(R-1) := by
  rw [g.level]
  linear_combination -g.large-3*R*g.second+3*R^2*g.first

end Frame

#print axioms build
#print axioms Frame.first
#print axioms Frame.second
#print axioms Frame.four
#print axioms Frame.value_eq
#print axioms Frame.terminal
#print axioms Frame.primitive
#print axioms Frame.direction

end ThreeCubesResearch.CubicReturn.Chord
