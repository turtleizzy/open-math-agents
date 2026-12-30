import Dec29ICNChordCube

/-! The common quadratic rows and the additional section over the cubic extension.
The equations for the latter use x=(r−α)X and y=2(r−α)Y. -/
namespace ThreeCubesResearch.ICN.Chord
set_option maxHeartbeats 2400000
variable {R : Type*} [CommRing R]

def quartic (S P B : R) := -3*B^4+6*S*B^2+12*P*B+S^2

theorem row (A B t n : R) (h : t^3-6*A*B*t+3*A*B*(A+B)=n) :
    (t-B)^3+(t-A)^3+(A+B-t)^3=n := by linear_combination h

theorem seed (u v A B n : R) (hs : 6*A*B=u^2+u*v+v^2)
    (hn : n=3*A*B*(A+B)-u*v*(u+v)) :
    (u-B)^3+(u-A)^3+(A+B-u)^3=n ∧
    (v-B)^3+(v-A)^3+(A+B-v)^3=n ∧
    (-u-v-B)^3+(-u-v-A)^3+(A+B-(-u-v))^3=n := by
  refine ⟨row A B _ _ ?_,row A B _ _ ?_,row A B _ _ ?_⟩
  · linear_combination -u*hs - hn
  · linear_combination -v*hs - hn
  · linear_combination (u+v)*hs - hn

theorem weier (x y z n B : R) (h : x^3+y^3+z^3=n) (hs : y+z=B) :
    (9*B^2*(y-z))^2=4*(-3*B*x)^3+27*B^3*(4*n-B^3) := by
  subst B
  linear_combination 108*(y+z)^3*h

theorem quartic_level (S P A B n : R) (hs : 6*A*B=S) (hn : 2*n=S*(A+B)+2*P) :
    3*B*(4*n-B^3)=quartic S P B := by
  unfold quartic
  linear_combination S*hs + 6*B*hn

theorem quartic_seed (t S P : R) (ht : t^3-S*t=P) :
    quartic S P t=(3*t^2-S)^2 := by
  unfold quartic
  linear_combination -12*t*ht

theorem vand_disc (u v : R) :
    4*(u^2+u*v+v^2)^3-27*(-u*v*(u+v))^2=(vand u v)^2 := by unfold vand;ring

theorem eisenstein (u v w : R) (hw : w^2+w+1=0) :
    let a := u-v*w
    let b := u-v*(-1-w)
    let j := 1+2*w
    j^2+3=0 ∧ a*b=u^2+u*v+v^2 ∧ a^3+b^3=vand u v ∧
      9*(-u*v*(u+v))=j*(b^3-a^3) := by
  dsimp only [vand]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination 4*hw
  · linear_combination -v^2*hw
  · linear_combination 3*v^2*(2*u+v)*hw
  · linear_combination -v*(12*u^2+12*u*v+v^2*(4*w^2+4*w+1))*hw

theorem cubic_section (a b j r P B : R) (hj : j^2+3=0) (hr : r^3=a^3+b^3)
    (hp : 9*P=j*(b^3-a^3)) :
    let d := r-a
    let x := 3*b*B^2+j*(r+a)*d*B
    let y := 9*(r+a)*B^3+6*j*b^2*B^2-3*(a*b)*d*B
    d*y^2=4*x^3+9*d^3*B^2*quartic (a*b) P B := by
  dsimp only [quartic]
  linear_combination
    (108*B^6+108*b*(r-a)*B^4+12*j*(r-a)^2*(2*a+r)*B^3)*hr +
    ((36*(r-a)*b^4-36*b*(r+a)^2*(r-a)^2)*B^4-4*j*(r+a)^3*(r-a)^3*B^3)*hj -
    12*(r-a)^3*B^3*hp

#print axioms row
#print axioms seed
#print axioms weier
#print axioms quartic_level
#print axioms quartic_seed
#print axioms vand_disc
#print axioms eisenstein
#print axioms cubic_section
end ThreeCubesResearch.ICN.Chord
