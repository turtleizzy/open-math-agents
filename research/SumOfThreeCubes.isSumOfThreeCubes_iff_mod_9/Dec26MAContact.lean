import Dec26MANormPell

/-! The moving linear divisor of the Pell norm. A quadratic contact
condition leaves one further rational root of the trace equation.
The output still requires common-denominator cancellation. -/
namespace ThreeCubesResearch.NormPell.Contact
open ThreeCubesResearch.NormPell

variable {F : Type*} [CommRing F]

def threshold (r j Y t : F) :=
  2*(r^2+1)*t^2 - 3*j*(r^2+3)*t + 3*(Y+3*j^2)

def third (r Y G p q : F) :=
  -9*Y*p + 27*r*Y*q - 9*r*G - 4*p*(p^2+3*q^2)

def fourth (r G p q : F) :=
  -9*G*(q+r*p)-(p^2+3*q^2)^2

theorem discriminant (r n a b : F) :
    let j := n-a*b^2
    let Y := quartic n a b
    (3*j*(r^2+3))^2-24*(r^2+1)*(Y+3*j^2) =
      3*(3*r^2+1)*(r^2-5)*j^2+96*(r^2+1)*b*n*(a-b)^2 := by
  dsimp [quartic]
  ring

theorem root_at_tangent {n a b : F} (hb : n=a^2*b) (r : F) :
    threshold r (n-a*b^2) (quartic n a b) 0 = 0 := by
  rw [hb]
  unfold threshold quartic
  ring

theorem threshold_form (r j Y t : F) :
    threshold r j Y t = 3*Y+((3*j-t)-t)*((3*j-t)-r^2*t) := by
  unfold threshold
  ring

theorem trace_quartic {r j Y G p q U V A B : F}
    (ha : A=U*(U^2-9*Y*V^2)) (hb : B=3*j*U^2*V-3*G*V^3) :
    (A*(U+p*V)+3*B*q*V)+3*r*(B*(U+p*V)-A*q*V) -
      ((U+p*V)^2+3*(q*V)^2)^2 =
    -3*(p+r*q-3*r*j)*U^3*V + (-9*Y+9*(q+r*p)*j-6*(p^2+q^2))*U^2*V^2 +
      third r Y G p q*U*V^3 + fourth r G p q*V^4 := by
  rw [ha,hb]
  unfold third fourth
  ring

theorem contact_root {r j Y G t p q U V A B : F}
    (hp : p=r*t) (hq : q=3*j-t) (ht : threshold r j Y t=0)
    (hu : U= -fourth r G p q) (hv : V=third r Y G p q)
    (ha : A=U*(U^2-9*Y*V^2)) (hb : B=3*j*U^2*V-3*G*V^3) :
    (A*(U+p*V)+3*B*q*V)+3*r*(B*(U+p*V)-A*q*V) =
      ((U+p*V)^2+3*(q*V)^2)^2 := by
  apply sub_eq_zero.mp
  rw [trace_quartic ha hb,show p+r*q-3*r*j=0 by rw [hp,hq];ring,
    show -9*Y+9*(q+r*p)*j-6*(p^2+q^2)=0 by
      rw [hp,hq];unfold threshold at ht;linear_combination -3*ht]
  rw [hu,hv]
  ring

theorem cubic_norm {n a b U V W K A B : F}
    (hw : W=U^2-3*radicand n a b*V^2)
    (hk : K=U^2-9*quartic n a b*V^2)
    (ha : A=U*K)
    (hb : B=3*(n-a*b^2)*U^2*V-
      3*obstruction (n-a^3) (n-b^3) (tangent n a b) (radicand n a b)*V^3) :
    n*W^3-(b*W+(a-b)*K)^3=(n-a^3)*(A^2+3*B^2) := by
  have hU : U^2=W+3*radicand n a b*V^2 := by rw [hw];ring
  have hK : K=W-4*3*(n-a^3)*(n-b^3)*V^2 := by
    rw [hk,hw]
    linear_combination 3*V^2*(quartic_formula n a b)
  have hB : B=V*(2*(n-b^3)*W+K*tangent n a b) := by
    rw [hb,hK,hw]
    generalize radicand n a b = E
    unfold obstruction tangent
    ring
  rw [ha,hB]
  exact norm_homogeneous hU hK

theorem quotient_norm {A B L T X Y D : F}
    (hx : X=A*L+3*B*T) (hy : Y=B*L-A*T) (hd : D=L^2+3*T^2) :
    X^2+3*Y^2=(A^2+3*B^2)*D := by
  rw [hx,hy,hd]
  ring

theorem pair_product {x y X Y : F} :
    (x*(X+Y)-2*y*Y)^3+(2*x*Y+y*(X-Y))^3 =
      ((x+y)*X+3*(x-y)*Y)*(x^2-x*y+y^2)*(X^2+3*Y^2) := by
  ring

theorem level {x y n a r Z W A B X Y D : F}
    (hn : n-a^3=x^3+y^3) (hr : x-y=r*(x+y))
    (hz : n*W^3-Z^3=(n-a^3)*(A^2+3*B^2))
    (hD : X^2+3*Y^2=(A^2+3*B^2)*D)
    (he : X+3*r*Y=D^2) :
    (x*(X+Y)-2*y*Y)^3+(2*x*Y+y*(X-Y))^3+(Z*D)^3=n*(W*D)^3 := by
  rw [pair_product, hD, hr, show (x+y)*X+3*(r*(x+y))*Y=(x+y)*D^2 by
    rw [←he];ring]
  rw [hn] at hz
  linear_combination -D^3*hz

#print axioms discriminant
#print axioms root_at_tangent
#print axioms contact_root
#print axioms cubic_norm
#print axioms quotient_norm
#print axioms level

end ThreeCubesResearch.NormPell.Contact
