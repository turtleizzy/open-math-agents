import Mathlib

/-! Arithmetic for the degree-six analysis in Dec29AGIPellQuartic.md.
The geometric and elliptic arguments are on paper. -/

namespace ThreeCubesResearch.AGI.PellQuartic

set_option maxHeartbeats 3000000

theorem tangent (a b n s : ℚ) (hn : n=2*a^3+b^3) :
    4*n*b^6-4*(n-a^2*s)^3-b^6*s^3 =
      (s-2*a)^2*((4*a^6-b^6)*s-4*a*n*(a^3+b^3)) := by
  rw [hn]
  ring

theorem quadricS (s z k A B C p u0 q : ℚ)
    (he : (z-k*s)^2+A*s+B*z+C=0)
    (hp : (A+k*B)*p = -1)
    (hu : 2*u0 = -B)
    (hq : q = p*(C-u0^2)) :
    s = p*(z-k*s-u0)^2+q := by
  rw [hq]
  linear_combination -p*he +p*(z-k*s)*hu + s*hp

def M (k : ℚ) := 1+4*k^3
def C (k : ℚ) := 8*k^3-1
def D (k : ℚ) := 6*k

def S (k x t : ℚ) := t^2+x-4*k*(k^3+1)
def Z (k y t : ℚ) := k*t^2+M k*t+y+(4*k^3-2)*k^2

def P (k x y t : ℚ) :=
  M k*t^3+6*k^2*M k*t^2+(12*k^4*M k+6*k^2*y+3*x/2)*t+
     32*k^9-24*k^6+12*k*(k^3+1)*y-9*k^2*x+2

def R (k x y t : ℚ) := M k*((S k x t)^3+4*(Z k y t)^3)-(P k x y t)^2

def w2 (k : ℚ) := 16*k^3+1
def w1 (k y : ℚ) := 256*k^7-64*k^4-32*k-24*k^2*y
def w0 (k y : ℚ) := 16*(k^4+k)*y^2+(-512*k^6-64*k^3+16)*y
def v2 (k : ℚ) := 9*k^2
def v1 (k y : ℚ) := 256*k^9+96*k^6-2+(24*k^4-12*k)*y
def v0 (k y : ℚ) := (16*k^6-16*k^3+4)*y^2-(384*k^8+192*k^5+24*k^2)*y
def W (k x y : ℚ) := w2 k*x^2+w1 k y*x+w0 k y
def V (k x y : ℚ) := v2 k*x^2+v1 k y*x+v0 k y

theorem residual (k x y t : ℚ) :
    R k x y t = R k x y 0+3*V k x y*t+3/4*W k x y*t^2 := by
  unfold R P S Z V W v2 v1 v0 w2 w1 w0 M
  ring

def res (a b c d e f : ℚ) := (a*f-c*d)^2-(a*e-b*d)*(b*f-c*e)

theorem resZero (a b c d e f x : ℚ)
    (h : a*x^2+b*x+c=0) (h' : d*x^2+e*x+f=0) : res a b c d e f = 0 := by
  rw [show c = -(a*x^2+b*x) by linear_combination h,
      show f = -(d*x^2+e*x) by linear_combination h']
  unfold res
  ring

theorem resultant (k y : ℚ) :
    res (w2 k) (w1 k y) (w0 k y) (v2 k) (v1 k y) (v0 k y) =
       16*y*(M k)^6*(y^3-6*C k*D k*y-4*(C k)^3-2*(D k)^3) := by
  unfold res v2 v1 v0 w2 w1 w0 C D M
  ring

theorem noTwo (a : ℚ) : a^3 ≠ 2 := by
  intro h
  have hv := congrArg (padicValRat 2) h
  have ht : padicValRat 2 2 = 1 := by
    simpa using padicValRat.self (show 1 < 2 by decide)
  rw [padicValRat.pow,ht] at hv
  omega

theorem noTwoRatio (a b : ℚ) (h : 2*a^3=b^3) : a=0 := by
  by_contra ha
  apply noTwo (b/a)
  rw [div_pow,← h]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ ha)

theorem noCubic (c d y : ℚ) (hc : c ≠ 0) : y^3-6*c*d*y-4*c^3-2*d^3 ≠ 0 := by
  intro h
  have h1 : 2*(2*c^2+d*y)^3=(y^2-2*c*d)^3 := by
    linear_combination -(4*c^3+y^3)*h
  have h2 := noTwoRatio _ _ h1
  have h3 : y^2-2*c*d=0 := by
    rw [h2] at h1
    simpa using h1.symm
  have he : 2*c^3=d^3 := by
    apply mul_left_cancel₀ (show 2*c ≠ 0 by positivity)
    linear_combination (2*c^2-d*y)*h2 + d^2*h3
  exact hc (noTwoRatio _ _ he)

theorem zeroY (k x y : ℚ) (hk : k < 0) (hm : M k ≠ 0)
    (hw : W k x y = 0) (hv : V k x y = 0) : y=0 := by
  have hc : C k ≠ 0 := by
    unfold C
    have h3 : 0 < (-k)^3 := pow_pos (neg_pos.mpr hk) _
    linarith
  have h := resZero _ _ _ _ _ _ x
    (show w2 k*x^2+w1 k y*x+w0 k y=0 from hw)
    (show v2 k*x^2+v1 k y*x+v0 k y=0 from hv)
  rw [resultant] at h
  by_contra hy
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hy)
    (pow_ne_zero _ hm)) (noCubic (C k) (D k) y hc) h

theorem zeroX (k x : ℚ) (hk : k < 0) (hm : M k ≠ 0)
    (hw : W k x 0 = 0) (hv : V k x 0 = 0) : x=0 := by
  have h0 : 512*k^9-192*k^6+132*k^3-1 ≠ 0 := by
    have h9 : 0 < (-k)^9 := pow_pos (neg_pos.mpr hk) _
    have h6 : 0 < (-k)^6 := pow_pos (neg_pos.mpr hk) _
    have h3 : 0 < (-k)^3 := pow_pos (neg_pos.mpr hk) _
    linarith
  apply (mul_eq_zero.mp (show -2*M k*(512*k^9-192*k^6+132*k^3-1)*x = 0 by
    unfold W w2 w1 w0 at hw
    unfold V v2 v1 v0 at hv
    unfold M
    linear_combination 9*k^2*hw-(16*k^3+1)*hv)).resolve_left
  exact mul_ne_zero (mul_ne_zero (by norm_num) hm) h0

theorem simpleZeros (k x y N : ℚ) (hk : k < 0) (hm : M k ≠ 0)
    (hR : ∀ t : ℚ, R k x y t = 4*M k*N) :
    N=(-M k)^3 := by
  have h1 := residual k x y 1
  have h2 := residual k x y (-1)
  rw [hR,hR] at h1 h2
  have hw : W k x y = 0 := by linear_combination -(2/3)*h1 - (2/3)*h2
  have hv : V k x y = 0 := by linear_combination -(1/6)*h1 + (1/6)*h2
  have hy := zeroY k x y hk hm hw hv
  subst y
  have hx := zeroX k x hk hm hw hv
  subst x
  have h := hR 0
  apply mul_left_cancel₀ (show -(4*M k) ≠ 0 by exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) hm))
  unfold R S Z P M at *
  linear_combination h

#print axioms tangent
#print axioms quadricS
#print axioms residual
#print axioms resultant
#print axioms simpleZeros

section Repeated
variable {K : Type*} [Field K]

theorem criticalValue (k t z b N : K) (h : t^6+4*z^3 = 4*N)
    (h' : t^5+2*z^2*(2*k*t+1)=0) (hz : z=k*t^2+t+b) :
    4*N = 4*z^3-2*t*z^2*(2*k*t+1) ∧ 4*N = 2*z^2*(t+2*b) := by
  constructor
  · linear_combination -h+t*h'
  · linear_combination -h+t*h'+4*z^2*hz

theorem criticalFactor (X Y r u : K)
    (h : X*r^2+r+Y-u*(X+1+Y)=0)
    (hX : 2*r*(r^4-u^2)*X = u^2-r^5)
    (hY : 2*(1-u^2)*Y = u^2*r-1) :
    2*(r-1)^2*(r-u)*(r^2*u+r^2+r*u+u^2+u)*(r^2-u)*(u-1)=0 := by
  linear_combination (2*r*(r^4-u^2))*(2*(1-u^2))*h -
    (r^2-u)*(2*(1-u^2))*hX - (1-u)*(2*r*(r^4-u^2))*hY

theorem reciprocal (r v : K) (hr : r ≠ 0) (hv : v ≠ 0)
    (h : r^2*(r*v)+r^2+r*(r*v)+(r*v)^2+r*v=0) :
    v+1/v = -1-(r+1/r) := by
  field_simp
  apply mul_left_cancel₀ hr
  linear_combination h

theorem quarticSquare (r v h : K) (hr : r ≠ 0) (hv : v ≠ 0)
    (h1 : h=r+1/r) (h2 : v+1/v = -1-h) :
    (h^2-4)*((h+1)^2-4)=((r-1/r)*(v-1/v))^2 := by
  have e : h+1 = -(v+1/v) := by rw [h2]; ring
  rw [e,h1]
  field_simp
  ring

theorem branchOne (r h X Y T N k : K)
    (hr : r ≠ 0) (hr' : r+1 ≠ 0)
    (hH : r*h=r^2+1) (hX : 2*(r+1)*X=-(h+1)) (hY : Y=r*X)
    (hT : T = -2*(X+1+Y)^2*(2*X+1)) (hT' : T ≠ 0)
    (hN : 2*N=T*(X+1+Y)^2*(1+2*Y)) (hk : k^3*T=X^3) :
    4*N*(h+1)^3 = k^3*(h-1)^6 := by
  have hz : 2*(X+1+Y) = -(h-1) := by linear_combination hX + 2*hY
  have he : (2*X+1)*r*(r+1) = -1 := by linear_combination r*hX - hH
  have he' : (1+2*Y)*(r+1) = -r^2 := by
    linear_combination r*hX - hH + 2*(r+1)*hY
  apply mul_left_cancel₀ hT'
  rw [show T*(4*N*(h+1)^3)=2*T*(2*N)*(h+1)^3 by ring,
      show T*(k^3*(h-1)^6)=k^3*T*(h-1)^6 by ring,hN,hk,hT]
  apply mul_left_cancel₀ (pow_ne_zero 3 hr')
  apply mul_left_cancel₀ (pow_ne_zero 2 hr)
  have hl :
      r^2*((r+1)^3*(2*(-2*(X+1+Y)^2*(2*X+1))*
        (-2*(X+1+Y)^2*(2*X+1)*(X+1+Y)^2*(1+2*Y))*(h+1)^3)) =
      8*(X+1+Y)^6*((2*X+1)*r*(r+1))^2*((1+2*Y)*(r+1))*(h+1)^3 := by
    generalize X+1+Y = a, 2*X+1 = b, 1+2*Y = c, h+1 = f, r+1 = g
    ring
  rw [hl,he,he',show h-1 = -(2*(X+1+Y)) by rw [hz]; ring,
      show h+1 = -(2*(r+1)*X) by rw [hX]; ring]
  generalize X+1+Y = a, r+1 = b
  ring

end Repeated

theorem tripleRoot (A B : ℚ) (h : 5=2*A+B)
    (h' : -5=2*A*B-2*A^2-B^2) : A=1 ∧ B=3 ∨ A=2 ∧ B=1 := by
  have ha : (A-1)*(A-2)=0 := by
    linear_combination h'/10+(B+5-4*A)*h/10
  rcases mul_eq_zero.mp ha with he|he
  · left
    constructor <;> linarith
  · right
    constructor <;> linarith

theorem elliptic (h w : ℚ) (hh : h≠1) (hw : (h^2-4)*((h+1)^2-4)=w^2) :
    let T := 1/(h-1)
    let U := -12*T-3
    (12*w*T^2)^2=U*(U-1)*(U+15) := by
  dsimp
  have hd : h-1 ≠ 0 := sub_ne_zero.mpr hh
  field_simp
  linear_combination -144*hw

#print axioms criticalValue
#print axioms criticalFactor
#print axioms reciprocal
#print axioms quarticSquare
#print axioms branchOne
#print axioms tripleRoot
#print axioms elliptic

end ThreeCubesResearch.AGI.PellQuartic
