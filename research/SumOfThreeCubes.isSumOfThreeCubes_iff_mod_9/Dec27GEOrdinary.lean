import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Laurent parametrization of the ordinary three-cubes surface. -/
namespace ThreeCubesResearch.Dec27GE.Ordinary
variable {K : Type*} [Field K] [CharZero K]

def A (t : K) := 3*(t+2)*(t+6)/8
def B (t : K) := 3*(t+2)*(t^3-2*t^2-36*t-24)/64
def C (t : K) := 9+9*t/2-t^3/8
def P (t : K) :=
  3*t^6+12*t^5-156*t^4-800*t^3+1488*t^2+13248*t+17856

def Z (p t s : K) := -s-3*p^2/s+p*t
def D (p t s : K) := s+6*p^3/s^2-3*p^2*t/s+3*p+p*t^2/4

theorem quartic (p t s : K) (hs : s≠0) :
    3*p^4+6*s*(Z p t s-s)*p^2+4*s^2*(D p t s-s)*p-s^2*(Z p t s+s)^2=0 := by
  unfold Z D
  field_simp
  ring

theorem level (p t s : K) (hs : s≠0) :
    ((s+D p t s)/2)^3+((s-D p t s)/2)^3+Z p t s^3 =
      A t*p*s^2+B t*p^2*s+C t*p^3 := by
  unfold A B C Z D
  field_simp
  ring

theorem discriminant (t : K) :
    B t^2-4*A t*C t=3*(t-6)*(t+2)*P t/4096 := by
  unfold A B C P
  field_simp
  ring

theorem mordell (m t X Y : K) (ha : A t≠0) (hx : X≠0)
    (hy : Y≠4*A t*m*B t)
    (he : Y^2=X^3+(4*A t*m)^2*(B t^2-4*A t*C t)) :
    ∃ x y z : K, x^3+y^3+z^3=m ∧
      x+y=(Y-4*A t*m*B t)/(2*A t*X) := by
  let s := (Y-4*A t*m*B t)/(2*A t*X)
  let p := 4*A t*m/X
  have hs : s≠0 := div_ne_zero (sub_ne_zero.mpr hy)
    (mul_ne_zero (mul_ne_zero (by norm_num) ha) hx)
  refine ⟨(s+D p t s)/2,(s-D p t s)/2,Z p t s,?_,by unfold s; ring⟩
  rw [level p t s hs]
  unfold p s
  field_simp
  linear_combination 4*m*he

end ThreeCubesResearch.Dec27GE.Ordinary

#print axioms ThreeCubesResearch.Dec27GE.Ordinary.quartic
#print axioms ThreeCubesResearch.Dec27GE.Ordinary.level
#print axioms ThreeCubesResearch.Dec27GE.Ordinary.discriminant
#print axioms ThreeCubesResearch.Dec27GE.Ordinary.mordell
