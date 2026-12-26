import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace ThreeCubesResearch.Dec26AnalyticVariableNormSeed

variable {R : Type*} [CommRing R]

def norm (u v : R) := u^2-u*v+v^2
def offset (h r : R) := h^2+h*r+r^2
def seed (m h r a : R) := norm a (2*a+offset h r)+m*(2*h+r)

/-- The generalized one-parameter seed with a free nonzero coefficient. -/
theorem polynomial_identity (m h r a y : R)
    (ha : 3*r*a = 1-m+h^3-r^3) :
    norm (a+(h+r)*y+y^2) (2*a+offset h r+r*y) =
      seed m h r a+y+(y^3-m)*(y+2*h+r) := by
  unfold seed norm offset
  linear_combination y*ha

theorem real_seed_relation (c h r : R)
    (hg : offset h r = (2*h+r)*c+2*c^2)
    (hc : 3*c^2*(c+2*h+r) = -1) :
    3*r*(-(h+r)*c-c^2) = 1-c^3+h^3-r^3 := by
  unfold offset at hg
  linear_combination (r-h-2*c)*hg-hc

theorem zero_mark (c h r : R)
    (hg : offset h r = (2*h+r)*c+2*c^2)
    (hc : 3*c^2*(c+2*h+r) = -1) :
    seed (c^3) h r (-(h+r)*c-c^2) = -c := by
  have h := polynomial_identity (c^3) h r (-(h+r)*c-c^2) c
    (real_seed_relation c h r hg hc)
  rw [hg] at h
  unfold norm at h
  ring_nf at h ⊢
  linear_combination -h

theorem inert_selector_at_zero (m : R) :
    (-m)^2+20*m*(-m)-8*m^2 = -27*m^2 := by ring

#print axioms polynomial_identity
#print axioms real_seed_relation
#print axioms zero_mark
#print axioms inert_selector_at_zero

end ThreeCubesResearch.Dec26AnalyticVariableNormSeed
