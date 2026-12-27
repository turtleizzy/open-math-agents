import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A rational one-parameter family of polynomial pairs of degrees 15 and 10.
Their square minus cube has degree 7. The identities use the numerator 8P
to retain integral coefficients in the ring calculations. -/
namespace ThreeCubesResearch.MAHall

section Ring
variable {R : Type*} [CommRing R]

def rel (u p : R) := 4*u^2*(p-1)^2+4*u*(p-1)+3*p^2-2*p

def g (u p : R) := 3*p^2*(2*u+p*(1+2*u))

def D (v t : R) := t^2+v

def C (u p v t : R) := (t+1-u)*D v t+p*(t+u)

def B (u p v t : R) := (t+1-u)^2*D v t+2*(t+1-u)*p*(t+u)+p^2

def A (u p v t : R) :=
  (t+1-u)^3*D v t+3*(t+1-u)^2*p*(t+u)+3*p^2*(t+1-u)+2*p^2*u

def E (u p v t : R) := p^2*(2*u*t+u^2-v)

def big (a U V : R) := 8*a^3+12*a*U+3*V
def small (a U : R) := a^2+U
def gap (a U V : R) := big a U V ^ 2-64*small a U ^ 3

theorem first_aux (u p v t : R) :
    2*(6*(B u p v t ^ 2-A u p v t*C u p v t)-g u p*D v t) =
    3*p^2*rel u p -
    3*p^2*(2*p*u+p+2*t^2+4*t-2*u^2+2*u+2)*(2*v-2*(1-u)*u-p*(1-2*u)) := by
  unfold A B C D g rel
  ring

theorem first [IsDomain R] [CharZero R] {u p v : R}
    (hr : rel u p=0) (hv : 2*v=2*(1-u)*u+p*(1-2*u)) (t : R) :
    6*((g u p*B u p v t)^2-A u p v t*(g u p^2*C u p v t))=g u p^3*D v t := by
  have h := first_aux u p v t
  rw [hr,hv] at h
  apply mul_left_cancel₀ (show (2:R)≠0 by norm_num)
  linear_combination g u p^2*h

theorem second (u p v t : R) :
    (g u p^2*C u p v t)^2-g u p*B u p v t*(g u p^3*D v t)=g u p^4*E u p v t := by
  unfold B C D E
  ring

def tail (U W e : R) :=
  72*U^3*e-3*U^2*W^2+54*U*W*e-2*W^3+81*e^2

theorem gap_first {a U V W : R} (h : 6*(U^2-a*V)=W) :
    gap a U V = -8*a^2*W+8*U^3-12*U*W+9*V^2 := by
  unfold gap big small
  rw [←h]
  ring

theorem gap_tail {a U V W e : R} (h : 6*(U^2-a*V)=W) (j : V^2-U*W=e) :
    9*V^2*gap a U V = tail U W e := by
  unfold tail
  rw [gap_first h,←j,←h]
  ring

theorem row [IsDomain R] [CharZero R] {u p v : R}
    (hr : rel u p=0) (hv : 2*v=2*(1-u)*u+p*(1-2*u)) (t : R) :
    9*(g u p^2*C u p v t)^2 *
      gap (A u p v t) (g u p*B u p v t) (g u p^2*C u p v t) =
      tail (g u p*B u p v t) (g u p^3*D v t) (g u p^4*E u p v t) :=
  gap_tail (first hr hv t) (second u p v t)

theorem cubes [IsDomain R] [CharZero R] {x y z h r a U V : R}
    (hx : 4*x=4*h+3*h*r^3*big a U V) (hy : 4*y=4*h-3*h*r^3*big a U V)
    (hz : z= -6*h*r^2*small a U) :
    8*(x^3+y^3+z^3-2*h^3)=27*h^3*r^6*gap a U V := by
  have e : (4*x)^3+(4*y)^3+64*z^3-128*h^3=216*h^3*r^6*gap a U V := by
    rw [hx,hy,hz]
    unfold gap
    ring
  apply mul_left_cancel₀ (show (8:R)≠0 by norm_num)
  linear_combination e

end Ring

section Field
variable {K : Type*} [Field K] [CharZero K]

def den (w : K) := w^2+4*w+7
def slope (w : K) := (w+1)*(w+3)/den w
def angle (w : K) := (w^2-1)/8
def off (u p : K) := (1-u)*u+p*(1-2*u)/2

theorem on_relation {w : K} (hw : den w≠0) : rel (angle w) (slope w)=0 := by
  unfold rel angle slope
  field_simp
  unfold den
  ring

theorem leading {w : K} (hw : den w≠0) :
    g (angle w) (slope w)=3*(w+1)^6*(w+3)^2/(2*den w^3) := by
  unfold g angle slope
  field_simp
  unfold den
  ring

theorem offset (u p : K) : 2*off u p=2*(1-u)*u+p*(1-2*u) := by
  unfold off
  ring

end Field

#print axioms row
#print axioms cubes
#print axioms on_relation
#print axioms leading
end ThreeCubesResearch.MAHall
