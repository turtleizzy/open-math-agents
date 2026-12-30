import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! Checks for Dec29AGIQuadraticTotal.md. The inertia argument, theta
characteristics, descent and Newton polygons are on paper. -/

namespace ThreeCubesResearch.AGI.QuadraticTotal

set_option maxHeartbeats 1800000

def F (z s : ℚ) := 2*z^3+(s-2*z)^3

/-- The cubic norm for θ³=2. -/
def N (a b c : ℚ) := a^3+2*b^3+4*c^3-6*a*b*c

theorem normFactor (z s : ℚ) :
    F z s = -6*N (z-2*s/3) (-s/3) (-s/6) := by
  unfold F N
  ring

theorem oddCoefficients (r s t p a : ℚ) (ht : 3*(t+p*s)=1+2*p^3) :
    N (a^2+r) (s+a) (t+p*a) - N (a^2+r) (s-a) (t-p*a) =
    12*a*(s^2-r*t+p*(2*t^2-r*s)) := by
  unfold N
  linear_combination -4*a^3*ht

theorem splitQuartic (a b c α d s u v : ℚ)
    (h1 : c=(a-α)*d^2*v^2)
    (h2 : b-α=(a-α)*d*(2*v-u^2)) :
    a*(d*s^2)^2+b*(d*s^2)+c-α*((d*s^2)^2+d*s^2) =
      (a-α)*d^2*(s^2+u*s+v)*(s^2-u*s+v) := by
  linear_combination h1 + d*s^2*h2

theorem normSquare (f d B W s : ℚ) :
    f*d^6*(W+B*s)*(W-B*s)-(-f*d^5*B^2)*(d*s^2) = f*(d^3*W)^2 := by
  ring

def C (p w : ℚ) :=
  p^3*(w^7+4*w^6-45*w^5+104*w^4-97*w^3+36*w^2-23*w+16)
  -3*p^2*(w^7-7*w^6+18*w^5-25*w^4+25*w^3-9*w^2-8*w+5)
  +3*p*(2*w^6-6*w^5+25*w^3-42*w^2+27*w-4)
  -w^7+2*w^6+9*w^5-32*w^4+46*w^3-45*w^2+41*w-19

def R (w : ℚ) := w^4-2*w^3+6*w^2-8*w+1
def S (w : ℚ) := -(w-2)*(w^3-3*w+4)
def T (w : ℚ) := (w-2)*(w^3-3*w^2+1)
def Z (p w : ℚ) := p*(w^3-3*w+4)-(w^3-3*w^2+1)

theorem normalize (p w : ℚ) :
    T w + p*S w = -(w-2)*Z p w := by
  unfold T S Z
  ring

theorem residual (p w : ℚ) :
    (6*p^2*(w-2)*Z p w+2*S w*(1+2*p^3))*((S w)^2+2*R w*T w)
    -(3*(w-2)*Z p w+2*T w*(1+2*p^3))*(2*R w*S w+2*(T w)^2)
    = 6*(w-2)^2*(w^3-2)*C p w := by
  unfold C R S T Z
  ring

theorem atTwo (p : ℚ) :
    C p 2 = -27*(p-1)*(p+1)*(2*p+1) := by
  unfold C
  ring

/-- On the singular cubic the descent class specializes to a cube. -/
theorem node (r : ℚ) :
    let x := r^2-1/9
    let y := r*(r^2+1/3)
    y^2 = x^3+(x+4/27)^2 ∧ y-x-4/27 = (r-1/3)^3 ∧ y+x+4/27=(r+1/3)^3 := by
  dsimp
  constructor
  · ring
  constructor <;> ring

theorem nodeFactor (x : ℚ) :
    x^3+(x+4/27)^2=(x+4/9)^2*(x+1/9) := by ring

theorem discriminantTail (x : ℚ) :
    (x-1)^3*(1-3*(x-1))^2 =
      9*x^5-51*x^4+115*x^3-129*x^2+72*x-16 := by ring

theorem ratioLevel (a b u : ℚ)
    (ha : a=b*u^3) (hu : (a+1)*u^2=b+1) (hneq : u≠1) :
    (u^4+u^3+u^2+u+1)^5*(a^2*(a+1)^3) =
    u^6*(u+1)^2*(u^2+u+1)^3 := by
  let D := u^4+u^3+u^2+u+1
  have hb : b*D= -(u+1) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hneq)
    unfold D
    linear_combination hu-u^2*ha
  have hx : D*a = -u^3*(u+1) := by
    rw [ha]
    linear_combination u^3*hb
  have hy : D*(a+1)=u^2+u+1 := by
    unfold D at hx ⊢
    linear_combination hx
  change D^5*(a^2*(a+1)^3)=_
  calc
    _ = (D*a)^2*(D*(a+1))^3 := by ring
    _ = _ := by rw [hx,hy]; ring

/-- If the odd count is a nonzero multiple of three and at most three,
the nondegenerate quadratic space has dimension two and all its nonzero
vectors are odd. Here the dimension is 2*r. -/
theorem fixedCount (r odd : ℕ) (h : 0<odd) (h3 : 3 ∣ odd) (hub : odd≤3)
    (hcount : 2^(2*r) = 2*odd+2^r ∨ 2^(2*r)+2^r=2*odd) :
    r=1 ∧ odd=3 := by
  have ho : odd=3 := by omega
  subst odd
  have hdiv : 2^r ∣ 2^(2*r) := pow_dvd_pow 2 (by omega)
  have hs : 2^r ∣ 6 := by
    rcases hcount with hp|hp
    · rw [hp] at hdiv
      exact (Nat.dvd_add_iff_left (dvd_refl (2^r))).mpr hdiv
    · rw [show (6:ℕ)=2^(2*r)+2^r by omega]
      exact Nat.dvd_add hdiv (dvd_refl _)
  have hr : r < 2 := by
    by_contra! hr
    have hd : 2^2 ∣ (6:ℕ) := dvd_trans (pow_dvd_pow 2 hr) hs
    norm_num at hd
  interval_cases r <;> norm_num at *

#print axioms normFactor
#print axioms oddCoefficients
#print axioms splitQuartic
#print axioms normSquare
#print axioms normalize
#print axioms residual
#print axioms atTwo
#print axioms node
#print axioms nodeFactor
#print axioms discriminantTail
#print axioms ratioLevel
#print axioms fixedCount

end ThreeCubesResearch.AGI.QuadraticTotal
