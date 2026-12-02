module

public import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring

namespace ThreeCubesResearch.TangentCuspContact

variable {R : Type*} [CommRing R]

public def g (a b n u v : R) := u^3+n*(b^3-a^3)*v^3
public def x (a b n u v : R) := a*(u^3-n*(a^3+2*b^3)*v^3)
public def y (a b n u v : R) := b*(u^3+n*(2*a^3+b^3)*v^3)
public def z (a b n u v : R) := -3*a*b*n*u*v^2

public theorem on_surface (a b n d u v : R) (hn : n*d^3=a^3+b^3) :
    x a b n u v ^ 3 + y a b n u v ^ 3 + (d*z a b n u v)^3 = n*(d*g a b n u v)^3 := by
  have eqn : x a b n u v ^ 3 + y a b n u v ^ 3 -
      (n*d^3)*27*a^3*b^3*n^2*u^3*v^6 - (n*d^3)*g a b n u v ^ 3 = 0 := by
    rw [hn]
    unfold x y g
    ring
  rw [←sub_eq_zero]
  convert eqn using 1
  unfold z
  ring

public theorem on_old_plane (a b n d u v : R) (hn : n*d^3=a^3+b^3) :
    a^2*x a b n u v + b^2*y a b n u v = n*d^2*(d*g a b n u v) := by
  rw [show n*d^2*(d*g a b n u v)=(n*d^3)*g a b n u v by ring,hn]
  unfold x y g
  ring

/-- The point at -2u/v is on the tangent plane centered at u/v. -/
public theorem moving_contact (a b n d u v : R) (hn : n*d^3=a^3+b^3) :
    x a b n u v ^ 2 * x a b n (-2*u) v +
    y a b n u v ^ 2 * y a b n (-2*u) v +
    (d*z a b n u v)^2 * (d*z a b n (-2*u) v) =
    n*(d*g a b n u v)^2 * (d*g a b n (-2*u) v) := by
  have eqn : x a b n u v ^ 2 * x a b n (-2*u) v +
      y a b n u v ^ 2 * y a b n (-2*u) v +
      (n*d^3)*54*a^3*b^3*n^2*u^3*v^6 -
      (n*d^3)*g a b n u v ^ 2*g a b n (-2*u) v = 0 := by
    rw [hn]
    unfold x y g
    ring
  rw [←sub_eq_zero]
  convert eqn using 1
  unfold z
  ring

end ThreeCubesResearch.TangentCuspContact
#print axioms ThreeCubesResearch.TangentCuspContact.on_surface
#print axioms ThreeCubesResearch.TangentCuspContact.on_old_plane
#print axioms ThreeCubesResearch.TangentCuspContact.moving_contact
