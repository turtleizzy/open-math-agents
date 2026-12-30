import Mathlib

/-! A quartic discriminant and its first derivatives at a signed sum of square roots. -/
namespace ThreeCubesResearch.LF

open scoped Classical
set_option maxHeartbeats 1800000

noncomputable section

variable {R : Type*} [CommRing R]


/-- The symmetric quartic vanishing on squares of four numbers adding to zero. -/
def quad (t a b c : R) := (t-a-b-c)^2-4*(a*b+b*c+c*a)
def disc (t a b c : R) := quad t a b c ^ 2 - 64*t*a*b*c
def grad (a t b c : R) := 4 * quad t a b c * (a-t-b-c) - 64*t*b*c
def common (d x y z : R) := -64*d^3*(x+y+z)*x*y*z*(x+y)*(y+z)*(z+x)

theorem quad_squares (d x y z : R) :
    quad (d*(x+y+z)^2) (d*x^2) (d*y^2) (d*z^2) = 8*d^2*(x+y+z)*x*y*z := by
  unfold quad
  ring

theorem disc_squares (d x y z : R) :
    disc (d*(x+y+z)^2) (d*x^2) (d*y^2) (d*z^2) = 0 := by
  rw [disc,quad_squares]
  ring

theorem grad_squares (d x y z : R) :
    x*grad (d*x^2) (d*(x+y+z)^2) (d*y^2) (d*z^2) = common d x y z := by
  rw [grad,quad_squares,common]
  ring

theorem grad_three (d x y z : R) :
    x*grad (d*x^2) (d*(x+y+z)^2) (d*y^2) (d*z^2) = common d x y z ∧
    y*grad (d*y^2) (d*(x+y+z)^2) (d*z^2) (d*x^2) = common d x y z ∧
    z*grad (d*z^2) (d*(x+y+z)^2) (d*x^2) (d*y^2) = common d x y z := by
  refine ⟨grad_squares ..,?_,?_⟩
  · rw [show x+y+z=y+z+x by ring,grad_squares,common,common]
    ring
  rw [show x+y+z=z+x+y by ring,grad_squares,common,common]
  ring

theorem disc_scale (k t a b c : R) :
    disc (k*t) (k*a) (k*b) (k*c) = k^4 * disc t a b c := by
  have h : quad (k*t) (k*a) (k*b) (k*c) = k^2 * quad t a b c := by unfold quad; ring
  rw [disc,h,disc]
  ring

#print axioms grad_three
#print axioms disc_squares

end
end ThreeCubesResearch.LF
