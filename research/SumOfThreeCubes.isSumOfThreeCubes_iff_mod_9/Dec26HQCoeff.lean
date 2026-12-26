import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Cast.Order

/-! Coefficient comparison for a monic quartic, a monic sextic
and a trace of degree at most three. -/

namespace ThreeCubesResearch.QuarticTrace

def base (a b c t : ℚ) : ℚ := (t^2+a)^2+b*t+c
def long (a b c d t : ℚ) : ℚ :=
  (t^2+a)^3+3/2*(t^2+a)*(b*t+c)+3/8*b^2+d
def short (e f l j t : ℚ) : ℚ := e*t^3+f*t^2+l*t+j

structure Coeff (a b c d e f l j m : ℚ) : Prop where
  six : -2*d-3*e^2=0
  five : b*c-4*e*f=0
  four : a*b^2+8*a*d-c^2+8*e*l+4*f^2=0
  three : 24*a*b*c-b^3-24*b*d-48*e*j-48*f*l=0
  two : 4*a^2*b^2+16*a^2*d-4*a*c^2-5*b^2*c+8*c*d+16*f*j+8*l^2=0
  one : 4*a^2*b*c-3*a*b^3-8*a*b*d+8*b*c^2-16*j*l=0
  zero : 48*a^3*b^2+128*a^3*d-48*a^2*c^2+72*a*b^2*c+192*a*c*d+9*b^4+
    48*b^2*d-64*c^3+64*d^2+192*j^2-64*m=0

private theorem vanish {A B C D E F G : ℚ}
    (h : ∀ t : ℚ, 64*A*t^6+96*B*t^5-48*C*t^4+8*D*t^3-24*E*t^2+24*F*t-G=0) :
    A=0 ∧ B=0 ∧ C=0 ∧ D=0 ∧ E=0 ∧ F=0 ∧ G=0 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · linear_combination (-20*h 0+15*h 1+15*h (-1)-6*h 2-6*h (-2)+h 3+h (-3))/46080
  · linear_combination (5*h 1-5*h (-1)-4*h 2+4*h (-2)+h 3-h (-3))/23040
  · linear_combination (-56*h 0+39*h 1+39*h (-1)-12*h 2-12*h (-2)+h 3+h (-3))/6912
  · linear_combination (-13*h 1+13*h (-1)+8*h 2-8*h (-2)-h 3+h (-3))/384
  · linear_combination (490*h 0-270*h 1-270*h (-1)+27*h 2+27*h (-2)-2*h 3-2*h (-3))/8640
  · linear_combination (45*h 1-45*h (-1)-9*h 2+9*h (-2)+h 3-h (-3))/1440
  · linear_combination -h 0

set_option maxHeartbeats 800000 in
theorem compare {a b c d e f l j m : ℚ}
    (h : ∀ t, long a b c d t ^ 2 + 3*short e f l j t ^ 2=base a b c t ^ 3+m) :
    Coeff a b c d e f l j m := by
  have v : ∀ t : ℚ,
      64*(-2*d-3*e^2)*t^6
      + 96*(b*c-4*e*f)*t^5
      - 48*(a*b^2+8*a*d-c^2+8*e*l+4*f^2)*t^4
      + 8*(24*a*b*c-b^3-24*b*d-48*e*j-48*f*l)*t^3
      - 24*(4*a^2*b^2+16*a^2*d-4*a*c^2-5*b^2*c+8*c*d+16*f*j+8*l^2)*t^2
      + 24*(4*a^2*b*c-3*a*b^3-8*a*b*d+8*b*c^2-16*j*l)*t
      - (48*a^3*b^2+128*a^3*d-48*a^2*c^2+72*a*b^2*c+192*a*c*d+9*b^4+
    48*b^2*d-64*c^3+64*d^2+192*j^2-64*m)=0 := by
    intro t
    have e := h t
    unfold long short base at e
    linear_combination -64*e
  obtain ⟨s,f,g,k,t,r,z⟩ := vanish v
  exact ⟨s,f,g,k,t,r,z⟩

#print axioms compare
end ThreeCubesResearch.QuarticTrace
