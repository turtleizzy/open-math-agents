import Dec26RSAxis

/-! Algebra for exact limiting directions on a real quadratic Pell conic.
The preparation at the finite places, norm theorems and generic rank
arguments are on paper. -/
namespace ThreeCubesResearch.RaySufficiency.PellDirection

variable {R : Type*} [CommRing R]

def Q (x y : R) := x^2-x*y+y^2

theorem direction {a b : R} (h : (a+b)^3+3*(a+b)*(a-b)^2=4) :
    4*(a^3+b^3-1)=0 := by
  linear_combination h

theorem normDirection {a b : R} (h : a^3+b^3=1) :
    (a+b)*Q a b=1 := by
  unfold Q
  linear_combination h

theorem product {w a b l L r : R} (hw : w^2+w+1=0)
    (h : a^3+b^3=1) (hL : a+b=l*L*r^3) :
    r^3*L*(l*(a+w*b))*(l*(b+w*a))=w*l := by
  linear_combination r^3*L*l^2*a*b*hw+w*l*h-w*l*(a^2-a*b+b^2)*hL

theorem liftScale {Z n g s G u v : R}
    (h : n=Z^3+s*u) (hG : G=g*u) (hv : v=g^2*s) :
    g^3*n=(g*Z)^3+v*G := by
  linear_combination g^3*h-v*hG-g*u*hv

theorem linearVariation (t s z : R) :
    t-(t+s)*z+s*z^2=(1-z)*(t-z*s) := by
  ring

theorem tripleProduct (u v w z : R) :
    (1+u*z^5)*(1+v*z^5)*(1+w*z^5)-1=
      (u+v+w)*z^5+(u*v+u*w+v*w+u*v*w*z^5)*z^10 := by
  ring

def phi (a b u v : R) := u+(a*b^2-a^2*b-b^3)*v
def X (a b u v : R) := a*u-b*v
def Y (a b u v : R) := b*u+(a-b)*v

theorem productCoordinates {w : R} (hw : w^2+w+1=0) (a b u v : R) :
    (a+w*b)*(1+u+w*v)=a+X a b u v+w*(b+Y a b u v) := by
  unfold X Y
  linear_combination b*v*hw

theorem derivative {a b : R} (h : a^3+b^3=1) (u v : R) :
    a^2*X a b u v+b^2*Y a b u v=phi a b u v := by
  unfold phi X Y
  linear_combination u*h

theorem expansion {a b : R} (h : a^3+b^3=1) (x y z : R) :
    (a+z^5*x)^3+(b+z^5*y)^3-1=
      3*z^5*(a^2*x+b^2*y)+z^10*(3*(a*x^2+b*y^2)+z^5*(x^3+y^3)) := by
  linear_combination h

theorem tangent (a b r : R) :
    a^2*(-b^2*r)+b^2*(a^2*r)=0 := by
  ring

theorem hessian {a b : R} (h : a^3+b^3=1) (r : R) :
    3*(a*(-b^2*r)^2+b*(a^2*r)^2)=3*a*b*r^2 := by
  linear_combination 3*a*b*r^2*h

theorem twoRoots {s r u v w : R} (h : w*u=s) (k : w*v=r) :
    s*v=r*u := by
  linear_combination u*k-v*h

theorem defect {n H x y s : R} (h : n= -H^3+s*Q x y) :
    (x+y-s)*Q x y=x^3+y^3-H^3-n := by
  unfold Q at *
  linear_combination h

#print axioms direction
#print axioms normDirection
#print axioms product
#print axioms liftScale
#print axioms linearVariation
#print axioms tripleProduct
#print axioms productCoordinates
#print axioms derivative
#print axioms expansion
#print axioms tangent
#print axioms hessian
#print axioms twoRoots
#print axioms defect

end ThreeCubesResearch.RaySufficiency.PellDirection
