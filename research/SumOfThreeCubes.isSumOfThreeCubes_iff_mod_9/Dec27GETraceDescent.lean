import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A pair of cubic extractions interchanges complementary products. -/

namespace ThreeCubesResearch.Dec27GE.TraceDescent

variable {K : Type*} [CommRing K]

theorem node (a b d : K) :
    b*(a-d)^3-a*(b-d)^3=(a-b)*(a*b*(a+b-3*d)+d^3) := by ring

theorem nodal_ratio {a b c d : K} (s : a+b+c=3*d) (p : a*b*c=d^3) :
    b*(a-d)^3=a*(b-d)^3 := by
  apply sub_eq_zero.mp
  rw [node]
  linear_combination (a-b)*a*b*s-(a-b)*p

theorem extract {p q r h d L : K} (s : p+q+r=3*d) (pr : p*q*r=L)
    (e : p=h^3*q) :
    let X:=h^2*q
    let Y:=h*q
    X^3=p^2*q ∧ Y^3=p*q^2 ∧ X*Y=p*q ∧ X^3+Y^3+L=3*d*X*Y := by
  dsimp only
  rw [e] at s pr ⊢
  refine ⟨by ring,by ring,by ring,?_⟩
  linear_combination h^3*q^2*s-pr

theorem rotate {X Y d L w : K} (hw : w^2+w+1=0)
    (e : X^3+Y^3+L=3*d*X*Y) :
    let A:=d+X+Y
    let B:=d+w*X+w^2*Y
    let C:=d+w^2*X+w*Y
    A+B+C=3*d ∧ A*B*C=d^3-L := by
  dsimp only
  constructor
  · linear_combination (X+Y)*hw
  · linear_combination e+(X+Y+d)*(X^2*w-X^2+X*Y*w^2-X*Y*w+X*Y+X*d+Y^2*w-Y^2+Y*d)*hw

theorem cycle {p q r h d L w k : K} (s : p+q+r=3*d) (pr : p*q*r=L)
    (e : p=h^3*q) (hw : w^2+w+1=0)
    (ek : d+w*(h^2*q)+w^2*(h*q)=k^3*(d+w^2*(h^2*q)+w*(h*q))) :
    let C:=d+w^2*(h^2*q)+w*(h*q)
    let U:=k^2*C
    let V:=k*C
    let a:=d+U+V
    let b:=d+w*U+w^2*V
    let c:=d+w^2*U+w*V
    a+b+c=3*d ∧ a*b*c=L := by
  obtain ⟨_,_,_,f⟩ := extract s pr e
  obtain ⟨s',pr'⟩ := rotate hw f
  have g := extract (d:=d) (L:=d^3-L) (r:=d+h^2*q+h*q)
    (by linear_combination s') (by linear_combination pr') ek
  obtain ⟨_,_,_,t⟩ := g
  simpa only [sub_sub_cancel] using rotate hw t

theorem level {s a b c n : K} (hs : a+b+c=2*s)
    (he : 3*(a*b*c)=s^3-n) :
    (s-a)^3+(s-b)^3+(s-c)^3=n := by
  have hc : c=2*s-a-b := by linear_combination hs
  rw [hc] at he ⊢
  linear_combination -he

#print axioms nodal_ratio
#print axioms cycle
#print axioms level

end ThreeCubesResearch.Dec27GE.TraceDescent
