import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Exact identities for the split pair-sum ratio. The integral mark has
pair sum uv and twice its difference is the plus form. The other mark has
pair sum c²uv and twice c times its difference is the minus form. -/
namespace ThreeCubesResearch.RadialSplitPrimeSummand

variable {R : Type*} [CommRing R]

def plus (a b u v : R) : R := a*u^2+b*v^2
def minus (a b u v : R) : R := a*u^2-b*v^2

theorem common_level (k c a b u v : R) (h : 3*a*b= -k*(1-c^6)) :
    4*k*(u*v)^3+3*(u*v)*(plus a b u v)^2 =
      4*k*c^6*(u*v)^3+3*(u*v)*(minus a b u v)^2 := by
  unfold plus minus
  linear_combination 4*(u*v)^3*h

theorem root_forms (delta c a b u v : R) (h : a*b=delta*(1-c^6)) :
    a*(minus a b u v-c^3*plus a b u v) =
        (1-c^3)*(a^2*u^2-delta*(1+c^3)^2*v^2) ∧
    a*(minus a b u v+c^3*plus a b u v) =
        (1+c^3)*(a^2*u^2-delta*(1-c^3)^2*v^2) := by
  unfold plus minus
  constructor
  · linear_combination (-(1+c^3)*v^2)*h
  · linear_combination ((c^3-1)*v^2)*h

theorem level_four_factors (delta c a b u v : R) (h : a*b=delta*(1-c^6)) :
    a^2*(4*(-3*delta)*(u*v)^3+3*(u*v)*(plus a b u v)^2) =
      3*u*v*(a^2*u^2-delta*(1+c^3)^2*v^2)*
        (a^2*u^2-delta*(1-c^3)^2*v^2) := by
  unfold plus
  linear_combination (u*v*(6*a^2*u^2*v^2+3*(a*b+delta*(1-c^6))*v^4))*h

theorem fixed_mark_cover (n k c s w' : R)
    (h : 4*n=k*(c^2*s)^3+3*(c^2*s)*w'^2) :
    3*s*(c*w')^2=4*n-k*s^3*c^6 := by
  linear_combination -h

end ThreeCubesResearch.RadialSplitPrimeSummand

#print axioms ThreeCubesResearch.RadialSplitPrimeSummand.common_level
#print axioms ThreeCubesResearch.RadialSplitPrimeSummand.root_forms
#print axioms ThreeCubesResearch.RadialSplitPrimeSummand.level_four_factors
#print axioms ThreeCubesResearch.RadialSplitPrimeSummand.fixed_mark_cover
