import Mathlib.Tactic

/-! Algebraic identities for the local cubic-coordinate obstruction. -/
namespace ThreeCubesResearch.AGI.CoordThree

variable {K : Type*} [Field K]

theorem cover (x y f Z n : K) (h : x^3+y^3+f^3=n)
    (hw : f^3*Z^3=f^3-n) :
    (-x)^3+(-y)^3=(f*Z)^3 := by
  rw [mul_pow,hw]
  linear_combination -h

theorem fermat (x y u : K) (h : x^3+y^3=1) (hu : u^2= -3) :
    (u*(x-y))^2*(x+y)=(x+y)^3-4 := by
  rw [mul_pow,hu]
  linear_combination -4 * h

theorem quadratic (r Z a : K) (h : r^2=1-Z^3) (ha : 4*a^3= -1) :
    r^2=1+4*(a*Z)^3 := by
  rw [h,mul_pow,← mul_assoc,ha]
  ring

theorem component (u Z : K) (h : u^3+Z^3=1) :
    (-u)^3+1=Z^3 := by
  linear_combination -h

#print axioms cover
#print axioms fermat
#print axioms quadratic
#print axioms component

end ThreeCubesResearch.AGI.CoordThree
