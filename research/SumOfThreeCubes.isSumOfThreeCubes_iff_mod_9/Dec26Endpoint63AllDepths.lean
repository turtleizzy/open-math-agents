import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Linear coefficient of the secant specializing to the local line. -/
namespace ThreeCubesResearch.Dec26Endpoint63AllDepths
variable {K : Type*} [Field K]

theorem arc_derivative {d z e : K} (he : z^2*e= -d^2) (u : K) :
    d^3+(-d+u)^3+(z+e*u)^3-z^3=
      u^2*(-3*d+3*z*e^2+u*(1+e^3)) := by
  linear_combination 3*u*he

theorem coefficient {a b k t : K} (hk : k*(t+b)=t+a) (v : K) :
    let r := (1-v)*a+v*b
    3*(r^2*(1-v+v*k)-(1-v)*a^2-v*k*b^2)=
      3*v*(1-v)*(b-a)*(1-k)*(r-t) := by
  dsimp only
  linear_combination -3*v*(1-v)*(b-a)*hk

theorem simple_slope {a b k t : K} (h : a ≠ b) (hk : k*(t+b)=t+a) :
    (b-a)^2*(1-k) ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr h.symm)) (sub_ne_zero.mpr ?_)
  intro e
  rw [←e,one_mul] at hk
  exact h (add_left_cancel hk.symm)

end ThreeCubesResearch.Dec26Endpoint63AllDepths

#print axioms ThreeCubesResearch.Dec26Endpoint63AllDepths.arc_derivative
#print axioms ThreeCubesResearch.Dec26Endpoint63AllDepths.coefficient
#print axioms ThreeCubesResearch.Dec26Endpoint63AllDepths.simple_slope
