import Dec30LFDiscriminant

/-! First-order expansion of the quartic discriminant over any ring with a square-zero element. -/
namespace ThreeCubesResearch.LF

open scoped Classical
set_option maxHeartbeats 1800000

noncomputable section

variable {R : Type*} [CommRing R]


variable {r : R}

theorem cubic_inc (h : r^2=0) (a x : R) :
    (a+r*x)^3=a^3+r*(3*a^2*x) := by
  linear_combination (3*a*x^2+r*x^3)*h

theorem prod_inc (h : r^2=0) (a b c x y z : R) :
    (a+r*x)*(b+r*y)*(c+r*z)=a*b*c+r*(x*b*c+a*y*c+a*b*z) := by
  linear_combination (x*y*c+a*y*z+x*b*z+r*x*y*z)*h

theorem quad_inc (h : r^2=0) (t a b c x y z : R) :
    quad t (a+r*x) (b+r*y) (c+r*z) = quad t a b c +
      r*(2*((a-t-b-c)*x+(b-t-c-a)*y+(c-t-a-b)*z)) := by
  unfold quad
  linear_combination ((x+y+z)^2-4*(x*y+y*z+z*x))*h

theorem disc_inc (h : r^2=0) (t a b c x y z : R) :
    disc t (a+r*x) (b+r*y) (c+r*z) = disc t a b c +
      r*(grad a t b c*x+grad b t c a*y+grad c t a b*z) := by
  have f (u v : R) : (u+r*v)^2=u^2+r*(2*u*v) := by linear_combination v^2*h
  have d (u v w : R) : 64*t*u*v*w=64*t*(u*v*w) := by ring
  have e : quad t b c a = quad t a b c := by unfold quad;ring
  have g : quad t c a b = quad t a b c := by unfold quad;ring
  simp only [disc,grad,d,quad_inc h,prod_inc h,f,e,g]
  ring

#print axioms disc_inc

end
end ThreeCubesResearch.LF
