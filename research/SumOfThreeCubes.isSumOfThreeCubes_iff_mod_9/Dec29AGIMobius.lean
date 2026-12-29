import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Polynomial identities for the elliptic family of rational transfers.
    The sign convention is Z^3 - X^3 - Y^3 = n D^3. -/
namespace ThreeCubesResearch.AGI.Mobius
variable {R : Type*} [CommRing R]

def beta (n p q v : R) := p^2*q+n*p*v^2+n*q^2*v
def gamma (n p q v : R) := p^2*v+p*q^2+n*q*v^2
def U (n p q : R) := p^3-n*q^3
def V (n p v : R) := p^3-n^2*v^3
def W (n q v : R) := q^3-n*v^3
def M (n p q v : R) := p^2-n*q*v

theorem difference (n p q v : R) :
    V n p v = U n p q+n*W n q v := by unfold U V W; ring

theorem factor (n p q v : R) :
    beta n p q v ^3 - n*gamma n p q v ^3 = U n p q*V n p v*W n q v := by
  unfold beta gamma U V W
  ring

theorem polar₁ (n p q v : R) :
    beta n p q v ^2*q-n*gamma n p q v ^2*v =
      W n q v*(p^4+n*p^2*q*v+(n*q*v)^2) := by
  unfold beta gamma W
  ring

theorem polar₂ (n p q v : R) :
    beta n p q v*q^2-n*gamma n p q v*v^2 =
      W n q v*(p^2+n*q*v) := by
  unfold beta gamma W
  ring

def B (n p q v y : R) := W n q v*M n p q v ^3+y^3
def X (n p q v x y : R) := x*B n p q v y
def Y (n p q v y : R) := y*(B n p q v y-3*p^2*M n p q v ^2*W n q v)
def Z (n p q v y : R) := beta n p q v*B n p q v y-3*p^2*q*y^3
def D (n p q v y : R) := gamma n p q v*B n p q v y-3*p^2*v*y^3

set_option maxHeartbeats 1500000 in
private theorem expand (a b n p q v c x y : R) :
    (a*c-3*p^2*q*y^3)^3 - n*(b*c-3*p^2*v*y^3)^3 - (x*c)^3 =
     (a^3-n*b^3-x^3)*c^3 -
     9*p^2*y^3*(a^2*q-n*b^2*v)*c^2 +
     27*p^4*y^6*(a*q^2-n*b*v^2)*c - 27*p^6*y^9*W n q v := by
  unfold W
  ring

set_option maxHeartbeats 1500000 in
private theorem combine (s a b w x y : R) :
    let m := a-b
    let c := w*m^3+y^3
    (s-x^3)*c^3-9*a*y^3*(w*(a^2+a*b+b^2))*c^2+
      27*a^2*y^6*(w*(a+b))*c-27*a^3*y^9*w -
      (y*(c-3*a*m^2*w))^3 = (s-x^3-y^3)*c^3 := by
  intro m c
  dsimp [c,m]
  ring

theorem residual (n p q v x y : R) :
    Z n p q v y ^3 - n*D n p q v y ^3 - X n p q v x y ^3 - Y n p q v y ^3 =
      (U n p q*V n p v*W n q v-x^3-y^3)*B n p q v y ^3 := by
  unfold Z D X Y
  rw [expand, factor, polar₁, polar₂]
  have h := combine (U n p q*V n p v*W n q v) (p^2) (n*q*v) (W n q v) x y
  rw [show n*p^2*q*v=p^2*(n*q*v) by ring, show p^4=(p^2)^2 by ring,
    show p^6=(p^2)^3 by ring]
  exact h

theorem transfer (n p q v x y : R) (h : x^3+y^3 = U n p q*V n p v*W n q v) :
    Z n p q v y ^3 - X n p q v x y ^3 - Y n p q v y ^3 = n*D n p q v y ^3 := by
  have hr := residual n p q v x y
  rw [← h] at hr
  linear_combination hr

theorem at_base (n p q v x y : R) (hb : beta n p q v = 0)
    (hg : gamma n p q v = 0) (hw : W n q v = 0) :
    D n p q v y = -3*p^2*v*y^3 ∧
    X n p q v x y = x*y^3 ∧ Y n p q v y = y^4 ∧ Z n p q v y = -3*p^2*q*y^3 := by
  simp only [D,X,Y,Z,B,hb,hg,hw]
  exact ⟨by ring, by ring, by ring, by ring⟩

/- The inverse of the map from the plane cubic to w^3-nh^3=d(d+n). -/
def ip (w h d : R) := w^2+d*h
def iq (w h d : R) := w*h+d
def iv (w h : R) := h^2-w

theorem inverse (n w h d : R) (he : w^3-n*h^3 = d*(d+n)) :
    let p := ip w h d
    let q := iq w h d
    let v := iv w h
    U n p q = d * W n q v ∧
    beta n p q v = w * W n q v ∧
    gamma n p q v = h * W n q v := by
  intro p q v
  dsimp [p,q,v,ip,iq,iv,beta,gamma,U,W]
  exact ⟨by linear_combination (d^2-d*h^3+3*d*h*w+w^3)*he,
    by linear_combination (-d*h^2+h*w^2+w*(d-h^3))*he,
    by linear_combination (-h^4+2*h^2*w-w^2)*he⟩

theorem inverse_scale (n p q v : R) :
    let a := beta n p q v
    let b := gamma n p q v
    let c := W n q v
    let d := U n p q
    (b^2-a*c)*q = (a*b+d*c)*v ∧
    (b^2-a*c)*p = (a^2+d*b)*v := by
  intro a b c d
  dsimp [a,b,c,d,beta,gamma,U,W]
  exact ⟨by ring, by ring⟩

theorem limit (n w d : R) (he : w^3=d*(d+n)) :
    W n (iq w 0 d) (iv w 0) = d*(d^2+n*d+n^2) := by
  unfold W iq iv
  linear_combination n*he

#print axioms difference
#print axioms factor
#print axioms polar₁
#print axioms polar₂
#print axioms residual
#print axioms transfer
#print axioms at_base
#print axioms inverse
#print axioms inverse_scale
#print axioms limit
end ThreeCubesResearch.AGI.Mobius
