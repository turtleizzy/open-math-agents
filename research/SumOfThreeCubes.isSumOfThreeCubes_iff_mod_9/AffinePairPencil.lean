import Mathlib.Tactic

/-! Affine pair-sum sections for a moving target. -/
namespace ThreeCubesResearch.AffinePairPencil

def A (a b : ℤ) := a^3+6*a^2*b+9*a*b^2+3*b^3
def B (a b : ℤ) := -3*b*(2*a^2+3*a*b+b^2)
def C (a b : ℤ) := -a*(a^2+6*a*b+3*b^2)

theorem affine_section (a b : ℤ) :
    A a b+B a b=a^3 ∧
    (A a b)^3+(B a b)^3+(C a b)^3=9*a^6*b^2*(2*a+b) := by
  dsimp [A,B,C]
  constructor <;> ring

theorem no_bad_fiber : ∀ a : ZMod 11, a^3-72*a-36≠0 := by decide +kernel

theorem example_1575 : (631:ℤ)^3+(-630:ℤ)^3+(-106:ℤ)^3=1575 := by norm_num

theorem weierstrass_equation {x y z n s : ℚ} (h : x^3+y^3+z^3=n) (hs : x+y=s) :
    (9*s^2*(x-y)/2)^2=(-3*s*z)^3+27*s^3*(n-s^3/4) := by
  rw [←hs]
  linear_combination 27*(x+y)^3*h

theorem point (t h : ℚ) :
    (h^3*t^3+9*h^2*t^2+18*h*t+9/2)^2 =
    (h^2*t^2+6*h*t+3)^3+9*h^3*t^3+54*h^2*t^2-27/4 := by ring

theorem finite_point_intercepts {α β γ δ k : ℚ}
    (ha : α≠0) (hγ : γ^2=3*α^2*(β+k))
    (hm : 2*γ*δ=3*α*β^2) (hδ : δ^2=β^3-27/4) :
    β^4+4*k*β^3-27*β-27*k=0 := by
  apply mul_left_cancel₀ (show 3*α^2≠0 by positivity)
  linear_combination (2*γ*δ+3*α*β^2)*hm - 4*δ^2*hγ - 12*α^2*(β+k)*hδ

#print axioms affine_section
#print axioms no_bad_fiber
#print axioms example_1575
#print axioms weierstrass_equation
#print axioms point
#print axioms finite_point_intercepts
end ThreeCubesResearch.AffinePairPencil
