import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Algebraic identities for the monomial pair-sum obstruction.
The period lattice and descent arguments are in the accompanying note.
-/
namespace ThreeCubesResearch.AGI.Monomial
variable {K : Type*} [CommRing K]

theorem pair {x y z s n : K} (h : x^3+y^3+z^3=n) (hs : s=x+y) :
    (36*(x-y))^2*s=(-12*z)^3-432*s^3+1728*n := by
  rw [hs]
  linear_combination 1728*h

theorem second (r a t : K) :
    (a*t)^2-r^3= -r^3+a^2*t^2 := by ring

theorem fourth (r z u t : K) (hu : u^2=3) :
    (u*r*z*t+z^3*t^3)^2 - (r+z^2*t^2)^3 =
      -r^3 + r*(2*u-3)*z^4*t^4 := by
  linear_combination (r*z*t)^2*hu

def H (r : K) := 729*r^4-2916*r^3+3024*r^2-576*r-256

def F (r z : K) :=
  135*r^3-216*r^2*z-216*r^2+48*r*z^2+288*r*z+80*r-64*z^2-64*z

def B (r z : K) := 12*r*(1+z)-9*r^2

def C (r z : K) := 16*r*(1+6*z)-6*r*B r z

def W (r z : K) := 8*B r z*C r z-3072*r*z^2

theorem shifted (t : K) :
    H (t+1) = 729*t^4-1350*t^2-360*t+5 := by
  unfold H
  ring

theorem signs :
    H (0:ℤ)= -256 ∧ H (1:ℤ)=5 ∧ H (2:ℤ)= -976 := by
  norm_num [H]

theorem sixthCoeff (r z : K) :
    (3*r-4)^2*(C r z^2-1024*r*z^3) =
    -4*r*(-243*r^4+972*r^3-1080*r^2+48*r*z+288*r-64*z+64)*F r z+
    16*r*(r-1)*(-9*r^2+12*r*z+6*r-4*z)*H r := by
  unfold C B F H
  ring

theorem fifthJet (r z t : K) :
    (32+48*r*t+4*B r z*t^2+C r z*t^3)^2-1024*r*(1+t+z*t^2)^3 =
    1024*(1-r)+48*r*F r z*t^4+W r z*t^5+(C r z^2-1024*r*z^3)*t^6 := by
  unfold W C B F
  ring

theorem fifth [IsDomain K] {r z : K} (hr : H r=0) (hz : F r z=0)
    (h : 3*r-4 ≠ 0) (t : K) :
    (32+48*r*t+4*B r z*t^2+C r z*t^3)^2-1024*r*(1+t+z*t^2)^3 =
    1024*(1-r)+W r z*t^5 := by
  have e : C r z^2-1024*r*z^3=0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h)
    rw [sixthCoeff,hr,hz]
    ring
  rw [fifthJet,e,hz]
  ring

#print axioms pair
#print axioms second
#print axioms fourth
#print axioms shifted
#print axioms signs
#print axioms sixthCoeff
#print axioms fifthJet
#print axioms fifth

end ThreeCubesResearch.AGI.Monomial
