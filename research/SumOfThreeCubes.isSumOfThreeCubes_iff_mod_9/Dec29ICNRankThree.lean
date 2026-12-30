import Dec29ICNLine
import Mathlib.Algebra.Field.Basic

/-! The three normalized marks and their maps to the projective line. -/

namespace ThreeCubesResearch.ICN.Line.RankThree

variable {R : Type*} [CommRing R]

theorem marks {a b c n j m r : R}
    (hs : a*b*(a+b) = n + c^3) (hm : coeff (quad a b) n c = m*r^3)
    (hj : j = a ∨ j = b ∨ j = -(a+b)) :
    let q := quad a b
    let A := third q n c j
    let D := denom q 1 c j
    A^3 + m*(r*j)^3 = n*D^3 ∧
    r*(c*n*D - c^3*A) = -3*c*q*(n-c^3)*(r*j) ∧
    A = -3*c*(j^3+c^3-2*n) ∧ D = -3*(j^3+n-2*c^3) := by
  dsimp only
  have h := relation (quad a b) n c j
  have he := roots hs j
  have hz : (j-a)*(j-b)*(j+(a+b)) = 0 := by
    rcases hj with rfl | rfl | rfl <;> simp
  rw [hz] at he
  rw [he, mul_zero, hm] at h
  refine ⟨?_,?_,?_,?_⟩
  · unfold denom
    linear_combination h
  · unfold denom third
    ring
  · unfold third
    linear_combination 3*c*he
  · unfold denom
    linear_combination 3*he

theorem projective_height (c n t u : R) :
    let a := c*(t + (c^3-2*n)*u)
    let d := t + (n-2*c^3)*u
    a - c*d = -3*c*(n-c^3)*u ∧
    (n-2*c^3)*a - c*(c^3-2*n)*d = 3*c*(n-c^3)*t := by
  dsimp only
  constructor <;> ring

theorem split_height {a b f E : R}
    (hs : a+b+f=0) (he : a*b*f = -E) :
    a^2 = a*(-b-f) ∧ a*(b*f) = -E ∧
    ∀ x : R, a*(x-b)*(x-f) = a*x^2 + a^2*x - E := by
  refine ⟨?_,?_,fun x => ?_⟩
  · linear_combination a*hs
  · linear_combination he
  · linear_combination -(a*x)*hs + he

theorem weierstrass {a b d n m : R} (h : a^3 + m*b^3 = n*d^3) :
    let X := n*a*d
    let Y := n*a^3
    Y*(Y+n*m*b^3) = X^3 := by
  dsimp only
  linear_combination n^2*a^3*h

theorem split_weierstrass (a b E : R) (h : a*b*(a+b) = E) :
    let X := -a*b
    let Y := -a^2*b
    Y*(Y+E) = X^3 := by
  dsimp only
  linear_combination a^2*b*h

theorem scaled {K : Type*} [Field K] {u v m r : K} (hr : r ≠ 0)
    (hm : u^3 + v^3 = m*r^3) :
    (u/r)^3 + (v/r)^3 = m := by
  rw [div_pow, div_pow, ← add_div, hm]
  exact mul_div_cancel_right₀ _ (pow_ne_zero 3 hr)

#print axioms marks
#print axioms projective_height
#print axioms split_height
#print axioms weierstrass
#print axioms split_weierstrass
#print axioms scaled

end ThreeCubesResearch.ICN.Line.RankThree
