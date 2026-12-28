import Mathlib

/-! Polynomial identities for symmetric Pell triples of degrees one, three and four. -/
namespace ThreeCubesResearch.IDQuarticPlane

theorem expansion {z l q p t m : ℚ}
    (hz : z=l+p) (hq : q=t-3*l-p) (hm : m=l^3+3*l^2*p+t*p^2) :
    m=z^3+p^2*q := by rw [hz,hq,hm]; ring

theorem completion (t l p : ℚ) :
    (-2*t*p-3*l^2)^2=9*l^4-4*t*l^3+4*t*(l^3+3*l^2*p+t*p^2) := by ring

def L (X u v : ℚ) := 3*(X^2+u*X+v)
def P (X u v : ℚ) :=
    -X^3-2*X^2*u+X^2-X*u^2+X*u-2*X*v+X-2*u*v+v+2
def Z (X u v : ℚ) := L X u v+P X u v
def Q (X u v : ℚ) := 27*X-3*L X u v-P X u v
def A (u v : ℚ) := 2*u+v^2-5
def B (u v : ℚ) := u^2+u*v^2-2*u-v^2+v-2

theorem affine (X u v : ℚ) :
    Z X u v^3+P X u v^2*Q X u v=
      -27*A u v*X^3-54*B u v*X^2+
      27*(-u^2*v^2+2*u*v^2-4*u*v-2*v^3+2*v^2+4*v+4)*X+
      54*(-u*v^3+v^3+v^2) := by
  unfold Z Q L P A B
  ring

def R (x T w v : ℚ) := x^2+(T+2*w)*x+2*T*w+2*v+w^2+1

theorem centered (x T w v : ℚ) :
    Q (T+x) (w+5-T) v=x*R x T w v+T*(w^2+1)+2*v*w-2 ∧
    Z (T+x) (w+5-T) v+Q (T+x) (w+5-T) v=
      -3*((2*(x+w)+1)*(T+x)+2*v) ∧
    P (T+x) (w+5-T) v+Q (T+x) (w+5-T) v=
      -9*((x+w+2)*(T+x)+v) := by
  unfold Q Z R L P
  constructor
  · ring
  constructor <;> ring

def D (w : ℚ) := w^2+1
def N (w v : ℚ) := 2*(1-v*w)
def U (w v : ℚ) := (w+5)*D w-N w v
def E (w v : ℚ) := 2*U w v+(v^2-5)*D w
def F (w v : ℚ) := 3*N w v*E w v+2*(U w v^2+U w v*D w*(v^2-2)-D w^2*(v^2-v+2))

theorem raw (w v : ℚ) :
    F w v=
      -2*v^3*(w^3+w)+2*v^2*(w^5+4*w^4+2*w^3+w^2+w+5)+
      2*v*(-w^4+w^3+17*w+1)+2*(w^6+8*w^5+15*w^4+18*w^3+26*w^2+10*w+4) := by
  unfold F E U D N
  ring

theorem shifted (W V : ℚ) :
    E (W-1) (V+1)=V^2*(W^2-2*W+2)+2*V*W^2+2*W^3 ∧
    F (W-1) (V+1)=
      V^3*(-2*W^3+6*W^2-8*W+4)+
      V^2*(2*W^5-2*W^4-14*W^3+36*W^2-36*W+24)+
      V*(4*W^5-6*W^4-12*W^3+36*W^2)+2*W^6+6*W^5-24*W^4+36*W^3 := by
  unfold F E U D N
  constructor <;> ring

#print axioms expansion
#print axioms completion
#print axioms affine
#print axioms centered
#print axioms raw
#print axioms shifted
end ThreeCubesResearch.IDQuarticPlane
