import Dec30LFRecover

/-! Contact determines the point, up to factors of the level and the scalar derivative. -/
namespace ThreeCubesResearch.LF

open scoped Classical
set_option maxHeartbeats 1800000

noncomputable section

variable {R : Type*} [CommRing R]


variable {n t a b c k x y z : R}

theorem square_cast (h : n*a=t*x^2) :
    n^2*(n*a^3) = t^3*(x^3)^2 := by
  rw [show n^2*(n*a^3)=(n*a)^3 by ring,h]
  ring

theorem den_at_contact (f : n=x^3+y^3+z^3)
    (p : n*a=t*x^2) (q : n*b=t*y^2) (r : n*c=t*z^2) :
    n^6*den n t a b c =
    64*t^11*x^3*y^3*z^3*(x^3+y^3)*(y^3+z^3)*(z^3+x^3) := by
  unfold den
  rw [mul_left_comm,show n^6=(n^2)^3 by ring,←grad_scale,square_cast p,
    square_cast q,square_cast r,mul_comm (n^2),f,grad_main]
  ring

theorem dual_forward (f : n=x^3+y^3+z^3)
    (p : n*a=t*x^2) (q : n*b=t*y^2) (r : n*c=t*z^2) :
    n^7*(den n t a b c*x-num n t a b c) = 0 := by
  have h := grad_link (t^3) (x^3) (y^3) (z^3)
  rw [←f,←square_cast p,←square_cast q,←square_cast r,
    mul_comm (t^3) (n^2),grad_scale,grad_scale] at h
  have u : t^2*x^4=n^2*a^2 := by rw [←mul_pow,p];ring
  unfold den num
  linear_combination
    t^2*x*h - n^6*grad (n*a^3) (t^3) (n*b^3) (n*c^3)*u

theorem dual_zero (f : n=x^3+y^3+z^3)
    (p : n*a=t*x^2) (q : n*b=t*y^2) (r : n*c=t*z^2) :
    n^8*dual n t a b c=0 := by
  rw [dual,show n^8=(n^2)^4 by ring,←disc_scale,square_cast p,
    square_cast q,square_cast r,mul_comm (n^2),f,disc_squares]

#print axioms den_at_contact
#print axioms dual_forward
#print axioms dual_zero

end
end ThreeCubesResearch.LF
