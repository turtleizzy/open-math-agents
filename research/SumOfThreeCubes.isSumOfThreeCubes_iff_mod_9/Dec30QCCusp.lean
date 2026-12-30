import Dec30QCFormula
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Two specializations at a zero of y³ − 1. The second allows the scale
to have a pole of arbitrary order in the same residue field. -/
namespace ThreeCubesResearch.QC

variable {R : Type*} [CommRing R]

def reduced (u v z n s t : R) :=
  (p0 u v*s^6 + p1 u v*n*s^3 + p2 u v*n^2)*t^9 +
    p3 u v*z^3*n^3*t^6 + p4 u v*z^6*n^4*t^3 + 64*z^9*n^5

theorem p_reduce (a b n g d t : R) (hd : a^3-b^3=g*d) :
    pNum a b n (g*t) = g^9 * reduced (a^3) (b^3) (a*d) n (g*t) t := by
  unfold pNum whole poly reduced
  rw [hd]
  ring

theorem q_reduce (a b r n g d t : R) (hd : a^3-b^3=g*d) :
    g^10 ∣ qNum a b r n (g*t) := by
  refine ⟨6*(9*a*b^2*d*(a^6-20*a^3*b^3-8*b^6))*r*t^5*
    (l0 (a^3) (b^3)*g^5*t^9 + l1 (a^3) (b^3)*n*g^2*t^6 +
      l2 (a^3) (b^3)*d*n^2*t^3 + l3 (a^3) (b^3)*d^4*n^3), ?_⟩
  unfold qNum hNum lNum
  rw [hd]
  ring

theorem center (v n s : R) :
    whole v v 0 n s = -(2*3^6)^3*v^12*s^9*(s^3+n)^2 := by
  unfold whole poly p0 p1 p2
  ring

theorem cusp (v z n t : R) :
    reduced v v z n 0 t =
      8*n^2*(z^3*n+729*v^4*t^3)^2*(8*z^3*n-729*v^4*t^3) := by
  unfold reduced p2 p3 p4
  ring

theorem cast_p (a b n s : ℤ) :
    ((pNum a b n s : ℤ) : R) = pNum (a:R) b n s := by
  unfold pNum whole poly p0 p1 p2 p3 p4
  push_cast
  rfl

theorem cast_h (a b : ℤ) : ((hNum a b : ℤ) : R) = hNum (a:R) b := by
  unfold hNum
  push_cast
  rfl

theorem cast_q (a b r n s : ℤ) :
    ((qNum a b r n s : ℤ) : R) = qNum (a:R) b r n s := by
  unfold qNum lNum l0 l1 l2 l3 hNum
  push_cast
  rfl

theorem cast_reduced (u v z n s t : ℤ) :
    ((reduced u v z n s t : ℤ) : R) = reduced (u:R) v z n s t := by
  unfold reduced p0 p1 p2 p3 p4
  push_cast
  rfl

#print axioms p_reduce
#print axioms q_reduce
#print axioms center
#print axioms cusp

end ThreeCubesResearch.QC
