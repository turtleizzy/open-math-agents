import Dec29FXPencil

/-!
Explicit Taylor formulas and the obstruction to lifting the extra
stationary residue in the determinant transform at three.
-/

namespace ThreeCubesResearch.FX.Wild

open Matrix ThreeCubesResearch.FX.Witt ThreeCubesResearch.FX.Pencil

variable {R : Type*} [CommRing R]

def D (x u : Tri R) : R := (A x u 0).det
def mul (t : R) (x : Tri R) : Tri R := (t*x.1,t*x.2.1,t*x.2.2)
def diag (t : R) : Tri R := (t,t,t)
def sq (x : Tri R) : Tri R := (x.1^2,x.2.1^2,x.2.2^2)
def quad (x : Tri R) : R := -x.1*(x.2.1+x.2.2)-(x.2.1-x.2.2)^2
def err (x u : Tri R) : R :=
  u.2.2*x.1*x.2.1+u.2.1*x.1*x.2.2+u.2.1*x.2.1^2+u.2.2*x.2.2^2-
    (u.2.1+u.2.2)*x.2.1*x.2.2
def lin (u : Tri R) : Tri R :=
  (-(u.2.1-u.2.2)^2,(u.2.2-u.2.1)*(u.1-u.2.1),(u.2.1-u.2.2)*(u.1-u.2.2))
def hess (x : Tri R) : Tri R :=
  (-x.2.1-x.2.2,-x.1-2*x.2.1+2*x.2.2,-x.1+2*x.2.1-2*x.2.2)
def aux (x u : Tri R) : Tri R :=
  (u.2.2*x.2.1+u.2.1*x.2.2,
   u.2.2*x.1+2*u.2.1*x.2.1-(u.2.1+u.2.2)*x.2.2,
   u.2.1*x.1+2*u.2.2*x.2.2-(u.2.1+u.2.2)*x.2.1)
def grad (x u : Tri R) : Tri R :=
  mul 3 (sq x)+mul (s u) (hess x)+mul 3 (aux x u)+lin u
def grad₃ (x u : Tri R) : Tri R :=
  sq x+mul (s u) (hess x)+mul 3 (aux x u)+mul 3 (lin u)

theorem scalar (x u : Tri R) (t : R) :
    D x (u+diag t) = D x u+t*e u+t^2*s u+t^3 := by
  simp [D,A,det_fin_three,diag,e,s]
  ring

theorem scale (x u : Tri R) (t : R) :
    D (mul t x) (mul t u) = t^3*D x u := by
  simp [D,A,det_fin_three,mul]
  ring

theorem expand (x u : Tri R) :
    D x u = F x+s u*quad x+3*err x u+dot (lin u) x+u.1*u.2.1*u.2.2 := by
  simp [D,A,det_fin_three,F,s,quad,err,lin,dot]
  ring

set_option maxHeartbeats 800000 in
theorem taylor (x u y : Tri R) (t : R) :
    D (x+mul t y) u = D x u+t*dot (grad x u) y+
      t^2*(s u*quad y+3*err y u+3*dot x (sq y))+t^3*F y := by
  rw [expand,expand]
  simp [F,s,quad,err,lin,dot,grad,hess,aux,sq,mul]
  ring

theorem scale_grad (x u : Tri R) :
    grad x (mul 3 u) = mul 3 (grad₃ x u) := by
  simp [grad,grad₃,hess,aux,sq,mul,lin,s]
  all_goals repeat' first | constructor | ring

theorem singular_value (u : Tri R) :
    D (s u,-s u,-s u) (mul 3 u) =
      5*s u^3-9*s u*e u+
        27*(-u.1*(u.2.1-u.2.2)^2-u.2.1^3-u.2.2^3) := by
  rw [expand]
  simp [F,s,e,quad,err,lin,dot,mul]
  ring

def sing (u x : Tri R) : Tri R := (s u,-s u,-s u)+mul 3 x

set_option maxHeartbeats 600000 in
theorem singular_shift₁ (u x : Tri R) (t : R) :
    ∃ r : R, D (sing u x+mul t (1,-1,0)) (mul 3 u) - D (sing u x) (mul 3 u) =
      9*t*(s u*(u.1-u.2.1)+3*r)+9*t^2*(u.2.1-u.2.2+x.1+x.2.1) := by
  refine ⟨u.1*u.2.1-u.1*u.2.2+u.1*x.1+u.1*x.2.1-u.1*x.2.2+
           u.2.1*u.2.2+u.2.1*x.1-u.2.1*x.2.1+u.2.1*x.2.2-
           u.2.2^2+2*u.2.2*x.2.1+x.1^2-x.2.1^2,?_⟩
  rw [taylor,scale_grad]
  simp [sing,grad₃,s,quad,err,lin,dot,hess,aux,sq,mul,F]
  ring

set_option maxHeartbeats 600000 in
theorem singular_shift₂ (u x : Tri R) (t : R) :
    ∃ r : R, D (sing u x+mul t (1,0,-1)) (mul 3 u) - D (sing u x) (mul 3 u) =
      9*t*(s u*(u.1-u.2.2)+3*r)+9*t^2*(-u.2.1+u.2.2+x.1+x.2.2) := by
  refine ⟨-u.1*u.2.1+u.1*u.2.2+u.1*x.1-u.1*x.2.1+u.1*x.2.2-
          u.2.1^2+u.2.1*u.2.2+2*u.2.1*x.2.2+u.2.2*x.1+u.2.2*x.2.1-
          u.2.2*x.2.2+x.1^2-x.2.2^2,?_⟩
  rw [taylor,scale_grad]
  simp [sing,grad₃,s,quad,err,lin,dot,hess,aux,sq,mul,F]
  ring

theorem rotated₁ (r : R) (y : Tri R) :
    r*quad y+dot (-r,0,r) (sq y) =
      r*quad (rot (rot y))+3*r*y.2.1*(y.2.2-y.1) := by
  simp [quad,dot,sq,rot]
  ring

theorem rotated₂ (r : R) (y : Tri R) :
    r*quad y+dot (-r,r,0) (sq y) =
      r*quad (rot y)+3*r*y.2.2*(y.2.1-y.1) := by
  simp [quad,dot,sq,rot]
  ring

def liftX (a b r : R) : Tri R :=
  (a^2+2*a*b+a*r+b^2+b*r+r^2,
   2*a*b-a*r+2*b^2+r^2, 2*a^2+2*a*b-b*r+r^2)
def liftU (a b : R) : Tri R := (a*b,-b*(a+b),-a*(a+b))
def fiber (a b r : R) : R := r^3+2*(a^2+a*b+b^2)*r-a*b*(a+b)

set_option maxHeartbeats 1200000 in
theorem lift_grad (a b r : R) :
    grad₃ (liftX a b r) (liftU a b) =
      mul (fiber a b r) (r+2*a+2*b,r-2*a,r-2*b) := by
  simp [grad₃,liftX,liftU,fiber,s,lin,aux,hess,sq,mul]
  all_goals repeat' first | constructor | ring

set_option maxHeartbeats 1700000 in
theorem lift_value (a b r : R) :
    D (liftX a b r) (mul 3 (liftU a b)) = 3*(fiber a b r)^2 := by
  rw [expand]
  simp [liftX,liftU,fiber,s,lin,F,quad,err,mul,dot]
  ring

theorem grad_shift (x u : Tri R) (t : R) :
    grad x (u+diag t)=grad x u := by
  simp [grad,diag,s,lin,aux,hess,sq,mul]
  all_goals repeat' first | constructor | ring

theorem grad_scale (x u : Tri R) (t : R) :
    grad (mul t x) (mul t u) = mul (t^2) (grad x u) := by
  simp [grad,s,lin,aux,hess,sq,mul]
  all_goals repeat' first | constructor | ring

theorem axis_stationary {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (x y z : K)
    (h₁ : 3*x^2 = y+z) (h₂ : 3*y^2 = x+2*y-2*z) (h₃ : 3*z^2 = x-2*y+2*z) :
    27*F (x,y,z) = 0 ∨ 27*F (x,y,z) = 8 ∨ 27*F (x,y,z) = -64 := by
  have hf : 2*(27*F (x,y,z)) = (27*x^3)*(8-27*x^3) := by
    simp only [F]
    linear_combination 27*((3*x^2)^2+3*x^2*(y+z)+(y+z)^2-2*x)*h₁ +
      27*(y+z)*h₂ + 27*(y+z)*h₃
  have hc : (y-z)*(3*(y+z)-4) = 0 := by linear_combination h₂-h₃
  rcases mul_eq_zero.mp hc with h | h
  · have hq : x*(27*x^3-4) = 0 := by
      linear_combination 3*(3*x^2+y+z)*h₁+4*h₂+(-9*y-3*z+8)*h
    rcases mul_eq_zero.mp hq with h0 | h4
    · left
      apply mul_left_cancel₀ h2
      rw [hf,h0]
      ring
    · right
      left
      apply mul_left_cancel₀ h2
      rw [hf,sub_eq_zero.mp h4]
      ring
  · have h9 : 9*x^2 = 4 := by linear_combination 3*h₁+h
    have hq : (27*x^3-8)*(27*x^3+8)=0 := by
      linear_combination ((9*x^2)^2+4*(9*x^2)+16)*h9
    rcases mul_eq_zero.mp hq with h8 | hn
    · left
      apply mul_left_cancel₀ h2
      rw [hf,sub_eq_zero.mp h8]
      ring
    · right
      right
      apply mul_left_cancel₀ h2
      have hh : 27*x^3 = -8 := by linear_combination hn
      rw [hf,hh]
      ring

#print axioms axis_stationary
#print axioms lift_grad
#print axioms lift_value
#print axioms grad_shift
#print axioms grad_scale
#print axioms scalar
#print axioms scale
#print axioms expand
#print axioms taylor
#print axioms scale_grad
#print axioms singular_value
#print axioms singular_shift₁
#print axioms singular_shift₂
#print axioms rotated₁
#print axioms rotated₂

end ThreeCubesResearch.FX.Wild
