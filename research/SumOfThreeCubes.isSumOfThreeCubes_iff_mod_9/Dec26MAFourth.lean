import Dec26MANumeratorForm

/-! A second point on the twist of level dH and its relation to the three
normalized Fermat descent functions, in homogeneous coordinates. -/
namespace ThreeCubesResearch.ReciprocalPlane.FourthPoint
open Compression CommonNumerator

section
variable {K : Type*} [CommRing K]

def X (A C R : K) := A^2*R-A*C^2-C*R^2
def Y (A C R : K) := A^2*C+A*R^2-C^2*R

theorem factor (A C R b : K) (hb : b^3=1) :
    X A C R+b*Y A C R=(R+b*C)*(A+b*R)*(A-b^2*C) := by
  unfold X Y
  linear_combination (C*R^2+C^2*A+b*C^2*R)*hb

theorem norm (A C R : K) :
    X A C R^3+Y A C R^3=(R^3+C^3)*(R^3+A^3)*(A^3-C^3) := by
  unfold X Y
  ring

theorem kappa (A C R b : K) (hb : b^3=1) :
    (-b^2*(X A C R+b*Y A C R))*(-b^2*(R+b*A))*(-b^2*(A-b*C))*(R+b^2*C)=
      (-b^2*(R+b*C))*(X A C R+b^2*Y A C R)*(R+b^2*A)*(A-b^2*C) := by
  have h1 : A+b*R = b*(R+b^2*A) := by linear_combination -A*hb
  have h2 : A+b^2*R = b^2*(R+b*A) := by linear_combination -A*hb
  have h3 : (b^2)^2=b := by linear_combination b*hb
  have h4 : (b^2)^3=1 := by rw [←pow_mul,show 2*3=3*2 by decide,pow_mul,hb,one_pow]
  rw [factor A C R b hb,factor A C R (b^2) h4,h1,h2,h3]
  linear_combination -b^4*(R+b*C)*(R+b^2*A)*(A-b^2*C)*(R+b*A)*(A-b*C)*(R+b^2*C)*hb

theorem third_fourth {R C A a c d l : K}
    (hc : R^3+C^3=d*(c*l)^3) (ha : R^3+A^3=d^2*(a*l)^3) :
    A^3+(-C)^3=d*H a c d*l^3 ∧
    X A C R^3+Y A C R^3=d*H a c d*(d*a*c*l^3)^3 := by
  have h : A^3-C^3=d*H a c d*l^3 := by
    unfold H
    linear_combination ha-hc
  refine ⟨by linear_combination h,?_⟩
  rw [norm,hc,ha,h]
  ring

theorem marked (d a c : K) :
    (-d^2*a^3)*(-d^2*a^3+d*H a c d)=(d*a*c)^3 ∧
      -d^2*a^3+d*H a c d=d*(-c)^3 := by
  unfold H
  constructor <;> ring

theorem quotient {x y z m : K} (h : x^3+y^3=m*z^3) :
    (-y^3)*(-y^3+m*z^3)=(-x*y)^3 ∧ -y^3+m*z^3=x^3 := by
  constructor
  · linear_combination y^3*h
  · linear_combination -h

end

variable {d g a c r p q f w : ℤ}

theorem from_test (h : test d r (g*c) (g*a) p q f w) :
    let G := f+p*H (g*a) (g*c) d
    G^3+(-f)^3=d*H a c d*(g*q)^3 ∧
    X G f w^3+Y G f w^3=d*H a c d*(d*a*c*(g*q)^3)^3 := by
  obtain ⟨hc,ha,_⟩ := match_data h
  exact third_fourth hc ha

#print axioms factor
#print axioms norm
#print axioms kappa
#print axioms third_fourth
#print axioms marked
#print axioms quotient
#print axioms from_test
end ThreeCubesResearch.ReciprocalPlane.FourthPoint
