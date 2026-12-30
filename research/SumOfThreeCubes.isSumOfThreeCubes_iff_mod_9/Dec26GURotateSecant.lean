import FormalConjectures.Wikipedia.SumOfThreeCubes
import Mathlib.Tactic.LinearCombination

/-! Secant return from a conjugate pair on a cubic surface. -/
namespace ThreeCubesResearch.GURotateSecant
open SumOfThreeCubes

section
variable {K : Type*} [CommRing K]

def V (n g h : K) := n+2*g^3+3*g*h
def B (g h : K) := g^2+h
def Q (n g h : K) := g*h+3*n
def P (n g h : K) := 6*g*n-2*h*(2*g^2+3*h)
def W (n g h : K) := h^2*(2*g^2+3*h)-3*g*n*(g^2+2*h)-3*n^2

theorem weight (n g h : K) :
    4*W n g h=12*B g h^3-3*V n g h^2-Q n g h^2 := by
  unfold W B V Q
  ring

theorem split (n g h s : K) :
    3*V n g h^2*(s^3-4*n)+s*(Q n g h*s+P n g h)^2+12*(n-B g h*s)^3=
      4*(s^2+g*s-2*g^2-3*h)*(3*g*n*(n+V n g h)-W n g h*s) := by
  unfold V Q P B W
  ring

theorem root {n g z h s t l : K} (lev : z^3=V n g h)
    (hs : W n g h*s=3*g*n*(n+z^3)) (ht : z^2*t=n-B g h*s)
    (hl : 3*z^3*l=Q n g h*s+P n g h) :
    3*z^6*(s^3+3*s*l^2+4*t^3-4*n)=0 := by
  calc
    _ = 3*(z^3)^2*(s^3-4*n)+s*(3*z^3*l)^2+12*(z^2*t)^3 := by ring
    _ = _ := by rw [ht,hl,lev,split,hs,lev,sub_self,mul_zero]

theorem directions {x y z n g h : K} (pair : x+y=g) (prod : x*y=B g h)
    (lev : z^3=V n g h) :
    x^3+y^3+z^3=n ∧ (x-y)^2= -3*g^2-4*h ∧
    g^2-4*( -2*g^2-3*h)= -3*(x-y)^2 := by
  subst g
  unfold B at prod
  unfold V at lev
  exact ⟨by linear_combination lev-3*(x+y)*prod,by linear_combination -4*prod,
    by linear_combination -12*prod⟩

end

variable {n g z h s t l : ℤ}

theorem level (hz : z≠0) (lev : z^3=V n g h) (hs : W n g h*s=3*g*n*(n+z^3))
    (ht : z^2*t=n-B g h*s) (hl : 3*z^3*l=Q n g h*s+P n g h) :
    s^3+3*s*l^2+4*t^3=4*n := by
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (root lev hs ht hl)).resolve_left (by positivity)

theorem integral (hz : z≠0) (lev : z^3=V n g h) (hs : W n g h*s=3*g*n*(n+z^3))
    (ht : z^2∣n-B g h*s) (hl : 6*z^3∣(Q n g h-3*z^3)*s+P n g h) :
    IsSumOfThreeCubes n := by
  obtain ⟨t,et⟩ := ht
  obtain ⟨a,ea⟩ := hl
  have ee := level hz lev hs et.symm (l:=s+2*a) (by linear_combination -ea)
  refine ⟨s+a,-a,t,?_⟩
  apply mul_left_cancel₀ (show (4:ℤ)≠0 by decide)
  linear_combination -ee

theorem from_minus_fifteen : IsSumOfThreeCubes (-10) := by
  exact integral (z:=1) (g:=1) (h:=3) (s:=30) (by decide) (by decide) (by decide)
    (by decide) (by decide)

#print axioms split
#print axioms directions
#print axioms integral
#print axioms from_minus_fifteen
end ThreeCubesResearch.GURotateSecant
