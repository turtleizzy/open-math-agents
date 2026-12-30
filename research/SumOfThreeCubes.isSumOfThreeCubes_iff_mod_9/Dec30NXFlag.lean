import Dec29FXUnitaryEis

/-! Linear inversion for the three cube coordinates at an isotropic vector. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

section
variable {R : Type*} [CommRing R]

def gate (w t A B C a b c : R) : R :=
  ((1-w)*C*b + (1-t)*c*B)*(C*c+w*A*b+t*a*B)

def rx (w t a b c : R) : R := -(a*c^2+w*a^2*b+t*b^2*c)
def ry (w _t a b c : R) : R := -w*(a^2*c+a*b^2+b*c^2)
def rz (w t a b c : R) : R := t*a^2*c+w*a*b^2+b*c^2

structure Edge (w t A B C a b c x y z p : R) : Prop where
  f : (y+z)*B^2+(t-w)*x*B*C-(y+w*z)*A*C = p*a
  g : (1-t)*x*A*C+(y+t*z)*C^2-(y+z)*A*B = p*c
  h : (y+w*z)*A^2+(w-1)*x*A*B-(y+t*z)*B*C = p*b

variable {w t A B C a b c x y z p q : R}

theorem inversion (s : w+t+1=0) (r : w*t=1) (u : A*a+B*c+C*b=0)
    (h : Edge w t A B C a b c x y z p) (j : Edge t w a b c A B C x y z q) :
    gate w t A B C a b c * x = p*rx w t a b c + q*rx t w A B C ∧
    gate w t A B C a b c * y = p*ry w t a b c + q*ry t w A B C ∧
    gate w t A B C a b c * z = p*rz w t a b c + q*rz t w A B C := by
  have te : t= -1-w := by linear_combination s
  subst t
  have e : w^2+w+1=0 := by linear_combination -r
  simp only [gate,rx,ry,rz]
  refine ⟨?_,?_,?_⟩
  · linear_combination
      (-a*b+c^2*w)*h.f + ((-1-w)*a*c-b^2)*h.g +
      ((1-w)*a^2+(2+w)*b*c)*h.h +
      (-A*B+C^2*(-1-w))*j.f + (w*A*C-B^2)*j.g +
      ((2+w)*A^2+(1-w)*B*C)*j.h +
      (-3*A*a*y+3*(1+w)*A*b*x-3*w*B*a*x+(1-w)*B*c*y+(2+w)*C*b*y)*u +
      (2*A^2*a^2*z+A^2*a*b*x+A*B*a^2*x+2*A*C*a*c*x-A*C*b^2*x-
        B^2*a*c*x-2*B*C*b*c*z+2*B*C*c^2*x+2*C^2*b*c*x)*e
  · linear_combination
      (-w*a^2+b*c)*h.g + (-w*a*b+(-1-w)*c^2)*h.h +
      ((1+w)*A^2+B*C)*j.g + ((1+w)*A*B+w*C^2)*j.h +
      ((1+2*w)*(A*b-B*a)*y-(2+w)*A*c*x+(w-1)*C*a*x)*u +
      (A^2*a*b*z+A^2*a*c*x+A*B*a^2*z+2*A*B*a*b*x+A*B*b*c*y+
        A*B*b*c*z+A*B*c^2*x+A*C*a^2*x-A*C*b^2*y-B^2*a*c*y+
        B*C*a*b*y+B*C*a*b*z+B*C*c^2*z+C^2*a*b*x+C^2*b*c*z)*e
  · linear_combination
      ((-1-w)*(a^2-b*c))*h.g + (w*(a*b-c^2))*h.h +
      (w*(A^2-B*C))*j.g + ((-1-w)*(A*B-C^2))*j.h +
      ((2*w+1)*((A*b-B*a)*z+(C*a-A*c)*x))*u +
      (-A^2*a*b*z+A^2*a*c*x-A*B*a^2*z-2*A*B*a*b*x+A*B*c^2*x+
        A*C*a^2*x-A*C*b^2*z-A*C*b*c*x-B^2*a*c*z-B*C*a*c*x+
        2*B*C*c^2*z+C^2*a*b*x+2*C^2*b*c*z)*e

end

#print axioms inversion

end ThreeCubesResearch.NX
