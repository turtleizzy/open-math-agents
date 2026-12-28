import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Algebraic part of the positive definite marked ternary construction. -/

namespace ThreeCubesResearch.Dec27GE.Positive

section Algebra
variable {R : Type*} [CommRing R]

def L (r s t v d : R) :=
  -4*t*(r^2-r*s+s^2)+(r+s)*t^2+3*r*v^2+3*s*d^2

def X (r s t d : R) := t^2+4*r*t+3*d^2-8*t*s

theorem split (n u z t v d : R) :
    L (u^2) (-z^2) t v d = 4*n ↔
    3*((u*v-z*d)*(u*v+z*d)) =
      4*n+4*t*(u^4+u^2*z^2+z^4)-(u^2-z^2)*t^2 := by
  unfold L
  constructor <;> intro h <;> linear_combination h

/-- The Pell move in difference coordinates. -/
theorem move (r s t v d j h : R)
    (hh : 4*(t-3*r*j^2)*h=X r s t d-12*r*j*v) :
    L r (s+h) t (2*j*h-v) d = L r s t v d := by
  unfold L
  unfold X at hh
  linear_combination -h*hh

theorem reverse_move (r s t v d j h : R)
    (hh : 4*(t-3*r*j^2)*h=X r s t d-12*r*j*v) :
    4*(t-3*r*(-j)^2)*(-h)=X r (s+h) t d-12*r*(-j)*(2*j*h-v) ∧
      2*(-j)*(-h)-(2*j*h-v)=v := by
  unfold X at *
  constructor
  · linear_combination hh
  · ring

theorem second_coordinate (r s t v d j h : R)
    (hh : 4*(t-3*r*j^2)*h=X r s t d-12*r*j*v) :
    2*(t-3*r*j^2)*(2*j*h-v) =
      2*((t-3*r*j^2)-2*t)*v+j*X r s t d := by
  linear_combination j*hh

theorem auxiliary_curve (n r s t v d : R) :
    16*t*(L r s t v d-4*n) =
      (t^2+4*r*t+3*d^2)^2-16*t*(4*n+4*r^2*t-r*t^2) +
      48*r*t*v^2-X r s t d^2 := by
  unfold L X
  ring

theorem mark_error (r s t v d : R) :
    L r s t v d - (4*(r-s)^3+r^3+3*r*v^2) =
      (t-(2*s-r))*((r+s)*(t+2*s-r)-4*(r^2-r*s+s^2))+3*s*(d^2-r^2) := by
  unfold L
  ring

theorem marked (r s v : R) :
    L r s (2*s-r) v r = 4*(r-s)^3+r^3+3*r*v^2 := by
  unfold L
  ring

end Algebra

theorem cubes_iff (n : ℤ) :
    (∃ x y z : ℤ, x^3+y^3+z^3=n) ↔
      ∃ r s t v d : ℤ, L r s t v d = 4*n ∧ t=2*s-r ∧ d=r ∧ 2 ∣ r-v := by
  constructor
  · rintro ⟨x,y,z,he⟩
    refine ⟨y+z, y+z-x, 2*(y+z-x)-(y+z), y-z, y+z, ?_, rfl, rfl, z, ?_⟩
    · rw [marked, ← he]
      ring
    · ring
  · rintro ⟨r,s,t,v,d,he,ht,hd,z,hz⟩
    subst t d
    refine ⟨r-s,r-z,z,?_⟩
    rw [marked] at he
    have hv : v=r-2*z := by omega
    rw [hv] at he
    have h4 : 4*((r-s)^3+(r-z)^3+z^3)=4*n := by linear_combination he
    omega

end ThreeCubesResearch.Dec27GE.Positive

#print axioms ThreeCubesResearch.Dec27GE.Positive.split
#print axioms ThreeCubesResearch.Dec27GE.Positive.move
#print axioms ThreeCubesResearch.Dec27GE.Positive.reverse_move
#print axioms ThreeCubesResearch.Dec27GE.Positive.second_coordinate
#print axioms ThreeCubesResearch.Dec27GE.Positive.auxiliary_curve
#print axioms ThreeCubesResearch.Dec27GE.Positive.mark_error
#print axioms ThreeCubesResearch.Dec27GE.Positive.marked
#print axioms ThreeCubesResearch.Dec27GE.Positive.cubes_iff
