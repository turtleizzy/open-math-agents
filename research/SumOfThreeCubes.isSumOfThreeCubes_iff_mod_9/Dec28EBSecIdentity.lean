import Dec28EBSecVec

namespace ThreeCubesResearch.FixedGrid

open NormGrid EisensteinResidual QuadraticAlgebra
variable {R : Type*} [CommRing R]

def delta (X Y : Vec R) (a b : R) := diff (sc a Y) (sc b X)
def prod3 (n : R) (X : Vec R) := mul n (mul n X X) X

theorem norm_delta (n x y z d a b c e w : R) (h : w^3=1) :
    N n (delta ⟨-z,d,0⟩ ⟨-c,e,0⟩ (x+w*y) (a+w*b)) =
    (a+w*b)^3*(x^3+y^3+z^3-n*d^3) - (x+w*y)^3*(a^3+b^3+c^3-n*e^3) +
      3*(x+w*y)*(a+w*b)*((a^2*x+b^2*y+c^2*z-n*e^2*d)*(x+w*y)
        -(x^2*a+y^2*b+z^2*c-n*d^2*e)*(a+w*b)) := by
  simp only [N,delta,diff,sc]
  linear_combination -(x*b-y*a)^3*h

set_option maxHeartbeats 900000 in
theorem row_delta (n x y z d a b c e : ℤ) :
    let U : Vec ℤ := ⟨-z,d,0⟩
    let V : Vec ℤ := ⟨-c,e,0⟩
    mul n (delta U V (x+y) (a+b))
      (factor n (delta (liftE U) (liftE V) ⟨x,y⟩ ⟨a,b⟩)) =
      plus (delta (prod3 n U) (prod3 n V)
        (x^3+y^3+z^3-n*d^3) (a^3+b^3+c^3-n*e^3))
        (mul n (mul n U V) (sc 3 (delta V U
          (a^2*x+b^2*y+c^2*z-n*e^2*d) (x^2*a+y^2*b+z^2*c-n*d^2*e)))) := by
  apply Vec.ext <;>
    simp only [delta,diff,sc,mul,factor,norm_eq,pol,liftE,re_mul,im_mul,re_sub,im_sub,
      re_intCast,im_intCast,Int.cast_id,prod3,plus,zero_mul,mul_zero,
      add_zero,zero_add,sub_zero] <;> ring

#print axioms norm_delta
#print axioms row_delta

end ThreeCubesResearch.FixedGrid
