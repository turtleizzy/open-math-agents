import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Equal values of a binary cubic, agreement of the homogeneous charts, and
exact cancellation in the third-point formula.
-/
namespace ThreeCubesResearch.AGI.Shared

def F (a b c d x y : ℤ) := a*x^3+b*x^2*y+c*x*y^2+d*y^3

def X (d p h x y : ℤ) := p*x-d*h*y^2

def Y (a b c p h x y : ℤ) := p*y+h*(a*x^2+b*x*y+c*y^2)

/-- Determinant of multiplication by p + h ((ax+by)t - ayt²)
on the basis 1,t,t² of the cubic field. -/
def N (a b c d p h x y : ℤ) :=
  let A := (a*x+b*y)*h
  let B := c*h*y+p
  let C := -(c*x+d*y)*h
  let L := -a*h*y
  let M := a*h*x
  let R := b*h*x+c*h*y+p
  p*(B*R-C*M)+d*h*y*(A*R-C*L)+d*h*x*(A*M-B*L)

theorem det (a b c d p h x y : ℤ) :
    x*Y a b c p h x y-y*X d p h x y = h*F a b c d x y := by
  unfold X Y F
  ring

theorem product (a b c d p h x y : ℤ) :
    F a b c d (X d p h x y) (Y a b c p h x y) = N a b c d p h x y * F a b c d x y := by
  unfold X Y F N
  ring

theorem primitive {a b c d p h x y : ℤ} (cop : IsCoprime x y)
    (unit : N a b c d p h x y=1) : IsCoprime (X d p h x y) (Y a b c p h x y) := by
  obtain ⟨r,s,e⟩ := cop
  let A := (a*x+b*y)*h
  let B := c*h*y+p
  let C := -(c*x+d*y)*h
  let L := -a*h*y
  let M := a*h*x
  let R := b*h*x+c*h*y+p
  refine ⟨r*(B*R-C*M)+s*(C*L-A*R),
    r*(d*h*y*R+d*h*x*M)+s*(p*R-d*h*x*L),?_⟩
  have u : N a b c d p h x y*(r*x+s*y) = 1 := by rw [unit,e,mul_one]
  unfold X Y
  dsimp [A,B,C,L,M,R]
  unfold N at u
  linear_combination u

theorem direction {x y X' Y' M g : ℤ} (cop : IsCoprime x y) (cop' : IsCoprime X' Y')
    (delta : x*Y'-y*X'=g*M) :
    ∃ k u v : ℤ, IsCoprime M k ∧ X'=k*x+M*u ∧ Y'=k*y+M*v := by
  obtain ⟨r,s,e⟩ := cop
  obtain ⟨t,w,e'⟩ := cop'
  refine ⟨r*X'+s*Y',-s*g,r*g,?_,?_,?_⟩
  · refine ⟨(w*r-t*s)*g,t*x+w*y,?_⟩
    linear_combination (t*X'+w*Y')*e+e'-(w*r-t*s)*delta
  · linear_combination -X'*e-s*delta
  · linear_combination -Y'*e+r*delta

theorem cubic (a b c d x y k M u v : ℤ) :
    M∣F a b c d (k*x+M*u) (k*y+M*v)-k^3*F a b c d x y := by
  refine ⟨k^2*(3*a*x^2*u+b*(x^2*v+2*x*y*u)+c*(y^2*u+2*x*y*v)+3*d*y^2*v)
    +M*k*(3*a*x*u^2+b*(y*u^2+2*x*u*v)+c*(x*v^2+2*y*u*v)+3*d*y*v^2)
    +M^2*F a b c d u v,?_⟩
  unfold F
  ring

theorem content {r k M P Q : ℤ} (cop : IsCoprime M k) (con : M∣Q-k^3*P)
    (div : r∣M) : r∣Q ↔ r∣P := by
  obtain ⟨u,hu⟩ := div
  obtain ⟨z,hz⟩ := con
  have cp : IsCoprime r k := by
    obtain ⟨t,w,e⟩ := cop
    exact ⟨t*u,w,by linear_combination e-t*hu⟩
  constructor
  · rintro ⟨q,hq⟩
    apply ((cp.mul_right cp).mul_right cp).dvd_of_dvd_mul_left
    exact ⟨q-u*z,by linear_combination hq-hz-z*hu⟩
  · rintro ⟨p,hp⟩
    exact ⟨k^3*p+u*z,by linear_combination hz+k^3*hp+z*hu⟩

/-- The two factors obtained by comparing the diagonal coefficients of
the nodal quadratic and the Hessian of the boundary cubic. -/
theorem hessian (a b c : ℤ) :
    let A := c^6-a^6
    let B := -3*a^4*b^2
    let C := -3*a^2*b^4
    let D := c^6-b^6
    a*(c^3+a^3)*(3*B*D-C^2)-b*(c^3+b^3)*(3*A*C-B^2) =
      -9*a^2*b^2*c^6*(a^3-b^3)*(a^3+b^3+c^3) := by
  dsimp
  ring

def G (n x y z d : ℤ) := x^3+y^3+z^3-n*d^3

def polar (n x y z d u v w e : ℤ) :=
  x^2*u+y^2*v+z^2*w-n*d^2*e

theorem polar_cancel {n M k x y z d u v w e i j l m : ℤ}
    (cop : IsCoprime M k) (cop3 : IsCoprime M 3)
    (P : G n x y z d=0) (Q : G n u v w e=0)
    (hx : x=k*u+M*i) (hy : y=k*v+M*j) (hz : z=k*w+M*l) (hd : d=k*e+M*m) :
    let A := polar n x y z d u v w e
    let B := polar n u v w e x y z d
    M^3∣A-k*B ∧ M^2∣B ∧ 3*(B-A)=G n (x-u) (y-v) (z-w) (d-e) := by
  subst x y z d
  let A := polar n (k*u+M*i) (k*v+M*j) (k*w+M*l) (k*e+M*m) u v w e
  let B := polar n u v w e (k*u+M*i) (k*v+M*j) (k*w+M*l) (k*e+M*m)
  have h : M^3∣A-k*B := by
    have cp := cop3.mul_right cop
    have cp3 : IsCoprime (M^3) (3*k) := by
      rw [pow_succ,pow_two]
      exact (cp.mul_left cp).mul_left cp
    apply cp3.dvd_of_dvd_mul_left
    refine ⟨-G n i j l m,?_⟩
    dsimp [A,B,polar,G]
    unfold G at P Q
    linear_combination P-k^3*Q
  refine ⟨h,?_,?_⟩
  · have cp : IsCoprime (M^2) k := by rw [pow_two]; exact cop.mul_left cop
    apply cp.dvd_of_dvd_mul_left
    obtain ⟨r,hr⟩ := h
    refine ⟨M*r-polar n i j l m u v w e,?_⟩
    dsimp [A,B,polar] at hr
    unfold polar
    unfold G at Q
    linear_combination hr+k^2*Q
  · unfold G at *
    unfold polar
    linear_combination -P+Q

theorem chord_cancel {A B M k x y u : ℤ}
    (h : M^3∣A-k*B) (b : M^2∣B) (r : x=k*y+M*u) : M^3∣B*x-A*y := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨t,ht⟩ := b
  exact ⟨t*u-s*y,by linear_combination B*r-y*hs+M*u*ht⟩

#print axioms det
#print axioms product
#print axioms primitive
#print axioms direction
#print axioms cubic
#print axioms content
#print axioms hessian
#print axioms polar_cancel
#print axioms chord_cancel
end ThreeCubesResearch.AGI.Shared
