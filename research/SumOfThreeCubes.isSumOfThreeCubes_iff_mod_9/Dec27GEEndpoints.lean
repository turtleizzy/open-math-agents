import Dec27GEChord
import Mathlib.Data.ZMod.Basic

/-! Integral quotient points with no lift at either endpoint. -/

namespace ThreeCubesResearch.Dec27GE.Gap

def Endpoint (n s A V m : ℤ) : Prop :=
  (6*s-A)^2+27*V^2=4*m ∧ A*m=9*n-s^3

def Lifts (n s m : ℤ) : Prop :=
  ∃ x y z : ℤ, x^3+y^3+z^3=n ∧ x+y+z=s ∧ x^2+y^2+z^2-x*y-y*z-z*x=m

theorem endpoint {M B d e f j s u v n : ℤ}
    (x : d^2+27*j^2=4*M) (y : e^2+27*f^2=4*M)
    (p : 27*j*f-d*e=2*B)
    (total : 6*s=(u^2+v^2)*d+u*v*e)
    (level : 9*n=s^3+d*u^2*v^2*((u^2+v^2)*M-u*v*B)) :
    Endpoint n s (d*u^2) (v*(u*f-v*j)) (v^2*((u^2+v^2)*M-u*v*B)) := by
  constructor
  · rw [total]
    linear_combination v^4*x + u^2*v^2*y - 2*u*v^3*p
  · linear_combination -level

theorem no_lift {n s m : ℤ}
    (test : ∀ x : ZMod 11, 3*x^3-3*(s:ZMod 11)*x^2+
      ((s:ZMod 11)^2-(m:ZMod 11))*x-(n:ZMod 11)+(s:ZMod 11)*(m:ZMod 11) ≠ 0) :
    ¬ Lifts n s m := by
  rintro ⟨x,y,z,rfl,rfl,rfl⟩
  apply test (x:ZMod 11)
  push_cast
  ring

/-- Both endpoints have integer coordinates and neither has an integer lift.
The third point on the line has rational coordinates and an integer lift. -/
theorem nonsplit_endpoints :
    Endpoint 62990119608 (-498) 10044 (-1440) 56455056 ∧
    Endpoint 62990119608 (-498) 1116 (-8640) 508095504 ∧
    ¬ Lifts 62990119608 (-498) 56455056 ∧
    ¬ Lifts 62990119608 (-498) 508095504 ∧
    (10044-1116 : ℤ)*((-9720)-13*(-8640)) = (141732-13*1116)*((-1440)-(-8640)) ∧
    (6*(-498)*13-141732 : ℤ)^2+27*(-9720)^2=4*52009776*13^2 ∧
    (141732 : ℤ)*52009776=13*(9*62990119608-(-498)^3) ∧
    Lifts 62990119608 (-498) 52009776 := by
  refine ⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩,no_lift ?_,no_lift ?_,
    by decide,by decide,by decide,4622,-2182,-2938,by decide,by decide,by decide⟩
  · decide
  · decide

theorem nonsplit_chord :
    ∃ X Y Z : ℤ, X^3+Y^3+Z^3=62990119608 := by
  exact chord_lift (l:=7) (h:=13) (b:=1) (d:=31) (e:=-131) (f:=-5) (j:=25)
    (s:=-498) (u:=18) (v:=6) (by decide) (by decide) (by decide) (by decide)
    (by rw [Int.isCoprime_iff_nat_coprime]; decide)
    (by rw [Int.isCoprime_iff_nat_coprime]; decide) (by decide) (by decide)

#print axioms endpoint
#print axioms nonsplit_endpoints
#print axioms nonsplit_chord

end ThreeCubesResearch.Dec27GE.Gap
