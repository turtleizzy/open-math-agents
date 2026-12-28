import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quadratic levels in the split model allowing a simple pole. -/
namespace ThreeCubesResearch.Dec27GE.Quadratic
variable {K : Type*}

def f [CommRing K] (r : K) := 8*r^2+20*r-1
def g [CommRing K] (r : K) := 64*r*(r-1)^3

theorem factor [CommRing K] (r : K) :
    f r^2-(8*r+1)^3=g r := by unfold f g; ring

theorem constant [CommRing K] (a : K) :
    let B := a^4-3*a^3+6*a^2-6*a+3
    let C := -a^3+2*a^2-3*a+1
    C^3+a*B*(a+B)=1 := by dsimp; ring

variable [Field K]

theorem quadratic (p h r : K) (hp : p≠0) (hh : h≠0) :
    let A := p^2/h
    let B := h^2*f r/p
    let C := -h*(8*r+1)
    C^3+A*B*(A+B)=p^3*f r+h^3*g r := by
  dsimp
  rw [←factor]
  field_simp
  ring

variable [CharZero K]

theorem cover (r p q : K) (hn : p*q*(r-1)≠0) :
    ∃ B : K, p^3*f r+q^3*r = ((1+8*r)*q/(4*(1-r)))^3 +
      (4*p^2*(r-1)/q)*B*(4*p^2*(r-1)/q+B) := by
  have hp := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
  have hq := right_ne_zero_of_mul (left_ne_zero_of_mul hn)
  have hr := right_ne_zero_of_mul hn
  have h' : 1-r≠0 := sub_ne_zero.mpr (sub_ne_zero.mp hr).symm
  let h := q/(4*(r-1))
  have hh : h≠0 := by unfold h; exact div_ne_zero hq (mul_ne_zero (by norm_num) hr)
  have e : -h*(8*r+1)=(1+8*r)*q/(4*(1-r)) := by unfold h; field_simp; ring
  have a : p^2/h=4*p^2*(r-1)/q := by unfold h; field_simp
  have t : h^3*g r=q^3*r := by unfold h g; field_simp; ring
  refine ⟨h^2*f r/p,?_⟩
  rw [←e,←a,←t]
  exact (quadratic p h r hp hh).symm

theorem simple_pole (p q A : K) (hp : p≠0) (ha : A≠0) :
    let C := -9*p^2/A-2*q
    let B := 27*p^3/A^2+9*p*q/A+q^2/(2*p)
    C^3+A*B*(A+B)=27*p^3+q^3+(9*p*q+q^4/(4*p^2))*A+q^2/(2*p)*A^2 := by
  dsimp
  field_simp
  ring

omit [CharZero K] in
theorem resolvent (p q r m : K)
    (h : m=p^3*f r+q^3*r) :
    (16*p^3*r+20*p^3+q^3)^2=q^6+40*p^3*q^3+432*p^6+32*p^3*m := by
  rw [h]
  unfold f
  ring

end ThreeCubesResearch.Dec27GE.Quadratic
#print axioms ThreeCubesResearch.Dec27GE.Quadratic.factor
#print axioms ThreeCubesResearch.Dec27GE.Quadratic.constant
#print axioms ThreeCubesResearch.Dec27GE.Quadratic.quadratic
#print axioms ThreeCubesResearch.Dec27GE.Quadratic.cover
#print axioms ThreeCubesResearch.Dec27GE.Quadratic.simple_pole
#print axioms ThreeCubesResearch.Dec27GE.Quadratic.resolvent
