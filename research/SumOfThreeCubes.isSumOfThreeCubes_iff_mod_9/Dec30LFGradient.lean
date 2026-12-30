import Dec30LFTangent

/-! First derivatives of the dual form invert the contact equations at a simple root. -/
namespace ThreeCubesResearch.LF

open scoped Classical
set_option maxHeartbeats 1800000

noncomputable section

variable {R : Type*} [CommRing R]


theorem grad_scale (k t a b c : R) :
    grad (k*t) (k*a) (k*b) (k*c) = k^3*grad t a b c := by
  unfold grad quad
  ring

theorem grad_main (d x y z : R) :
    grad (d*(x+y+z)^2) (d*x^2) (d*y^2) (d*z^2) =
    64*d^3*x*y*z*(x+y)*(y+z)*(z+x) := by
  have h (a b c t : R) : quad a t b c = quad t a b c := by unfold quad;ring
  rw [grad,h,quad_squares]
  ring

theorem grad_link (d x y z : R) :
    x*grad (d*x^2) (d*(x+y+z)^2) (d*y^2) (d*z^2) =
    -(x+y+z)*grad (d*(x+y+z)^2) (d*x^2) (d*y^2) (d*z^2) := by
  rw [grad_squares,grad_main,common]
  ring

theorem grad_euler (t a b c : R) :
    t*grad t a b c+a*grad a t b c+b*grad b t c a+c*grad c t a b = 4*disc t a b c := by
  unfold grad disc quad
  ring

theorem grad_identity (t a b c : R) :
    a*(grad a t b c)^2-t*(grad t a b c)^2 =
      16*(a-t)*(quad t a b c+4*b*c)*disc t a b c := by
  unfold grad disc quad
  ring

theorem grad_cyclic (a t b c : R) :
    grad a t b c = grad a b c t := by unfold grad quad; ring

theorem disc_cyclic (t a b c : R) :
    disc t a b c = disc t b c a := by unfold disc quad; ring

#print axioms grad_link
#print axioms grad_identity
#print axioms grad_euler

end
end ThreeCubesResearch.LF
