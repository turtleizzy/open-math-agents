import Dec29FXQuadGeometry

/-! Scaled entries of the three rows, the split circle, and cube-sum repair. -/

namespace ThreeCubesResearch.FX.Quad

variable {R : Type*} [CommRing R] {r x t u z w f D a b c n : R}

def X (s y z : R) := 2*(y+z)-s
def Y (s : R) := 2*s
def Z (y z : R) := y-z

theorem circle (hx : x^2+t^2=1) (hz : 2*z=x-t) :
    (x+t)^2=2-4*z^2 ∧ 4*z^2-1= -2*x*t := by
  constructor
  · linear_combination 2*hx + (2*z+x-t)*hz
  · linear_combination hx + (2*z+x-t)*hz

theorem split_circle (hx : x-t=2*z) (hy : x+t=w)
    (hw : w^2=2-4*z^2) : 2*(x^2+t^2-1)=0 := by
  linear_combination (x-t+2*z)*hx + (x+t+w)*hy + hw

theorem quadratic_entry (hr : r^2=D) (hp : 4*z^2-1= -2*r) (v : R) :
    X v (v*z^2) (v*z^2) ^ 2 - D * Y v ^ 2 = 0 ∧
    Z (v*z^2) (v*z^2) = 0 := by
  unfold X Y Z
  constructor
  · linear_combination v^2*(4*z^2-1-2*r)*hp + 4*v^2*hr
  · ring

theorem eis_entry (hw : w^2+w+1=0) (v : R) :
    2*X v (v*w^2) (v*w)+3*Y v = 0 ∧
    4*Z (v*w^2) (v*w)^2 + 3*Y v ^ 2 = 0 := by
  unfold X Y Z
  constructor
  · linear_combination 4*v*hw
  · linear_combination 4*v^2*(w^2-3*w+3)*hw

theorem mixed_square (hu : u^2= -3) (hr : r^2=D)
    (hw : 6*w=3-2*u*r) :
    3*(12*w^2-3+4*D+4*u*r)=0 := by
  linear_combination (6*w+3-2*u*r)*hw + 4*r^2*hu - 12*hr

theorem mixed_entry (hr : u^2= -3*D)
    (hw : 12*w^2=3-4*D-4*u) (hf : 12*f^2=3-4*D+4*u) (v : R) :
    2*(3*X v (v*w^2) (v*f^2)+2*D*Y v)=0 ∧
    48*(3*Z (v*w^2) (v*f^2)^2+D*Y v ^ 2)=0 := by
  unfold X Y Z
  constructor
  · linear_combination v*hw+v*hf
  · linear_combination v^2*(12*w^2-12*f^2-8*u)*hw
      - v^2*(12*w^2-12*f^2-8*u)*hf + 64*v^2*hr

theorem eis_level (h : w^2+w+1=0) (ha : a^3+b^3+c^3=n) :
    a^3+(w*b)^3+(w^2*c)^3=n := by
  linear_combination ha+(w-1)*(b^3+(w^3+1)*c^3)*h

theorem level (ha : a^3+b^3+c^3=n) (z : R) :
    a^3+(z*b)^3+(z*c)^3=z^3*n+(1-z^3)*a^3 := by
  linear_combination z^3*ha

theorem first_level (ha : a^3+b^3+c^3=n) (z : R) :
    (z*a)^3+b^3+c^3=n+(z^3-1)*a^3 := by
  linear_combination ha

theorem sign_choice (ha : 2*a^3 ≠ 0) (b c : R) :
    a^3+b^3+c^3 ≠ 0 ∨ (-a)^3+b^3+c^3 ≠ 0 := by
  by_cases h : a^3+b^3+c^3=0
  · right
    intro j
    apply ha
    linear_combination h-j
  · exact Or.inl h

theorem rim_point (hx : 2*(x-1)^2= -1) : x^2+(x-2)^2=1 := by
  linear_combination hx

#print axioms circle
#print axioms split_circle
#print axioms quadratic_entry
#print axioms eis_entry
#print axioms mixed_square
#print axioms mixed_entry
#print axioms eis_level
#print axioms level
#print axioms first_level
#print axioms sign_choice
#print axioms rim_point
end ThreeCubesResearch.FX.Quad
