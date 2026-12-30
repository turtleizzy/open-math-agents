import Dec30NXQuotient

/-! Area of the two cubic trace vectors. -/

namespace ThreeCubesResearch.NX
open NormGrid

set_option maxHeartbeats 4500000

variable {R : Type*} [CommRing R]

def cross (u v : Vec R) : Vec R :=
  ⟨u.s*v.t-u.t*v.s,u.t*v.r-u.r*v.t,u.r*v.s-u.s*v.r⟩

def outputs (w t A B C a b c p q : R) : Vec R :=
  ⟨p*rx w t a b c+q*rx t w A B C,
   p*ry w t a b c+q*ry t w A B C,
   p*rz w t a b c+q*rz t w A B C⟩

def levelPlane (w t A B C a b c : R) : Vec R :=
  ⟨3*A*a+((1-w)*C*b+(1-t)*c*B),B*b+A*c+a*C,B*b+w*A*c+t*a*C⟩

theorem area {w t A B C a b c : R}
    (s : w+t+1=0) (r : w*t=1) (u : A*a+B*c+C*b=0) :
    cross (outputs w t A B C a b c 1 1) (outputs w t A B C a b c w t) =
      sc (-gate w t A B C a b c) (levelPlane w t A B C a b c) := by
  have te : t= -1-w := by linear_combination s
  subst t
  have e : w^2+w+1=0 := by linear_combination -r
  apply Vec.ext <;> simp only [cross,outputs,levelPlane,sc,gate,rx,ry,rz]
  · linear_combination
      (3*A^2*B*a*b*c-4*A^2*C*a^2*c-3*A^2*C*a*b^2+A^2*C*b*c^2-7*A*B^2*a^2*c+
        4*A*B^2*b*c^2+3*A*B*C*a^2*b-3*A*C^2*b^3-4*B^3*a*c^2+
        2*B^2*C*a*b*c+B^2*C*c^3-B*C^2*a^2*c+5*B*C^2*a*b^2+
        2*B*C^2*b*c^2+C^3*b^2*c+w*(4*A^2*C*a*b^2+2*A^2*C*b*c^2-
        4*A*B^2*a^2*c-A*B^2*b*c^2-2*A*B*C*b^2*c+A*C^2*b^3-
        B^3*a*c^2+2*B^2*C*a*b*c-2*B*C^2*a^2*c+B*C^2*a*b^2))*e+
      (3*A*B*b*c*w-3*A*B*b*c+3*A*C*a*c+3*A*C*b^2*w+3*A*C*b^2-3*B^2*a*c*w-
        3*B*C*a*b*w-6*B*C*a*b+3*B*C*c^2*w+3*B*C*c^2-3*C^2*b*c*w)*u
  · linear_combination
      (3*A^2*B*a^2*c-A^2*B*a*b^2-A^2*B*b*c^2+A^2*C*a^2*b-2*A^2*C*a*c^2+A*B^2*a^2*b+
        A*B^2*a*c^2-2*A*B^2*b^2*c+2*A*B*C*a*b*c-A*B*C*b^3-
        2*A*C^2*a^2*c+A*C^2*a*b^2-B^3*a*b*c-2*B^2*C*a^2*c+
        2*B^2*C*b*c^2-B*C^2*a^2*b+2*B*C^2*b^2*c+w*(2*A^2*B*a^2*c-
        2*A^2*B*a*b^2-2*A^2*C*a^2*b+2*A^2*C*b^2*c+2*A*B^2*a^2*b-2*A*B^2*b^2*c-2*B^2*C*a^2*c+2*B^2*C*a*b^2))*e+
      (-A*B*a*c*w-2*A*B*a*c+2*A*B*b^2*w+A*B*b^2+A*C*a*b*w-A*C*a*b+A*C*c^2*w+
        2*A*C*c^2-2*B^2*a*b*w-B^2*a*b-C^2*a*c*w+C^2*a*c)*u
  · linear_combination
      (-A^2*B*a^2*c-A^2*B*a*b^2+A^2*C*a^2*b+2*A^2*C*a*c^2-A^2*C*b^2*c+A*B^2*a^2*b-
        2*A*B^2*b^2*c-3*A*B*C*a*b*c-A*B*C*b^3+A*B*C*c^3+
        2*A*C^2*a^2*c+A*C^2*a*b^2+A*C^2*b*c^2-B^3*a*b*c+
        2*B^2*C*a^2*c-B^2*C*b*c^2+B*C^2*a^2*b+B*C^2*a*c^2-
        3*B*C^2*b^2*c+C^3*a*b*c+w*(-2*A^2*B*a^2*c-
        2*A^2*B*a*b^2-A^2*B*b*c^2+2*A^2*C*a^2*b-3*A^2*C*b^2*c+
        2*A*B^2*a^2*b-A*B^2*a*c^2-2*A*B^2*b^2*c+A*C^2*a*b^2+
        3*B^2*C*a^2*c+2*B^2*C*a*b^2+2*B^2*C*b*c^2+B*C^2*a^2*b-2*B*C^2*b^2*c))*e+
      (2*A*B*a*c*w+A*B*a*c+2*A*B*b^2*w+A*B*b^2-2*A*C*a*b*w-A*C*a*b+A*C*c^2*w-
        A*C*c^2-2*B^2*a*b*w-B^2*a*b+3*B*C*b*c-C^2*a*c*w-2*C^2*a*c)*u

#print axioms area

end ThreeCubesResearch.NX
