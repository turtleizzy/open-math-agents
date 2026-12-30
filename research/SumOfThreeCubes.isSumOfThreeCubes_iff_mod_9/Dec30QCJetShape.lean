import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A jet for the face of degree 81 and its homogeneous expansion. -/
namespace ThreeCubesResearch.QC

namespace Jet

variable {A : Type*} [CommRing A]

def shape (u m p q : A) : A :=
  q^3 - p*m^2 + p^3 + u*p^2*q + u^2*p*q^2

theorem translate (u h m p q : A) (h3 : (3:A)=0) :
    shape u (p*h^3+m) p (p*h^2+q) =
    p^3 + q^3 + p^2*h^3*m - p*m^2 + u*p^2*(p*h^2+q) +
      u^2*p*(p*h^2+q)^2 := by
  unfold shape
  linear_combination (p^2*h^4*q+p*h^2*q^2-p^2*h^3*m) * h3

theorem template (t y : A) (h3 : (3:A) = 0) (ht : t^27=0) :
    let P := 1 + t^4*y^2
    let M := P*(y^27-t^18*y^9)
    let Q := P*(y^18-t^3*y^6-t^12*y^24)
    shape (t^9) M P Q = 1 := by
  let p := 1 + t^4*y^2
  let a := t^12*y^6
  let r := y^27-t^18*y^9
  let s := y^18-t^3*y^6-t^12*y^24
  have e : s^3 - r^2 + 1 + t^9*s + t^18*s^2 = 1-a+a^2 := by
    unfold s r a
    linear_combination (t^24*y^66-t^21*y^24+2*t^15*y^48-t^12*y^60+t^6*y^30-t^3*y^42)*h3 +
      (t^15*y^48-t^9*y^72-t^9*y^18+2*t^6*y^30-2*t^3*y^42-3*y^54)*ht
  have h : p^3 = 1+a := by
    unfold p a
    linear_combination (t^4*y^2 + t^8*y^4) * h3
  change shape (t^9) (p*r) p (p*s) = 1
  calc
    _ = p^3 * (s^3 - r^2 + 1 + t^9*s + t^18*s^2) := by unfold shape; ring
    _ = 1 + a^3 := by rw [e,h]; ring
    _ = 1 := by unfold a; linear_combination t^9*y^18 * ht

theorem outer_cube (t a : A) (h3 : (3:A) = 0) :
    (t^54*(1+t^6)*(1-t^18) + a*t^81*(1+t^6))^3 =
    (t^81*(1+t^6))^2 * ((1+t^6)*(1-t^54 + a^3*t^81)) := by
  have h : (1-t^18 + a*t^27)^3 = 1-t^54+a^3*t^81 := by
    linear_combination (-t^18+t^36+(1-t^18)^2*a*t^27+(1-t^18)*a^2*t^54)*h3
  rw [← h]
  ring

#print axioms translate
#print axioms template
#print axioms outer_cube

end Jet

end ThreeCubesResearch.QC
