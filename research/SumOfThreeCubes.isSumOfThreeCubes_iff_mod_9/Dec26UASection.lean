import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic

/-! The exceptional Laurent section for a monomial pair sum. -/
namespace ThreeCubesResearch.UASection

section Algebra
variable {R : Type*} [CommRing R]

def X (a b : R) :=
  64*a^18 + 288*a^15*b^3 - 144*a^12*b^6 - 54*a^6*b^12 - 27*b^18

def Y (a b : R) := X (-a) b * (-1)

def Z (a b : R) := -12*a^5*b*(16*a^12 + 12*a^6*b^6 + 9*b^12)

def D (a b : R) := 108*a^9*b^9

theorem cubic (a b : R) :
    X a b ^ 3 + Y a b ^ 3 + Z a b ^ 3 = 4 * D a b ^ 3 := by
  unfold Y X Z D
  ring

theorem sum (a b : R) : X a b + Y a b = 576*a^15*b^3 := by
  unfold Y X
  ring

theorem isogeny (x y B : R) (h : y^2 = x^3+B) :
    (y*(x^3-8*B))^2 = (x^3+4*B)^3 - 27 * B * (x^2)^3 := by
  linear_combination (x^3-8*B)^2 * h

end Algebra

theorem generated {K : Type*} [Field K] [CharZero K] (r t : K) (ht : t ≠ 0) :
    let x := r * X t 1 / D t 1
    let y := r * Y t 1 / D t 1
    let z := r * Z t 1 / D t 1
    x^3+y^3+z^3 = 4*r^3 ∧ x+y = 16*r*t^6/3 := by
  dsimp only
  have hd : D t 1 ≠ 0 := by unfold D; simp [ht]
  constructor
  · field_simp
    linear_combination r^3 * cubic t 1
  · rw [← add_div, ← mul_add, sum]
    unfold D
    field_simp
    ring

theorem rational_section (r : ℚ) :
    ∃ x y z : RatFunc ℚ, x^3+y^3+z^3 = 4*(algebraMap ℚ (RatFunc ℚ) r)^3 ∧
      x+y = 16*(algebraMap ℚ (RatFunc ℚ) r)*RatFunc.X^6/3 := by
  exact ⟨_, _, _, generated (algebraMap ℚ (RatFunc ℚ) r) RatFunc.X RatFunc.X_ne_zero⟩

theorem example_scaled (r : ℤ) :
    (127*r)^3 + (449*r)^3 + (-444*r)^3 = 4*(108*r)^3 := by ring

#print axioms cubic
#print axioms rational_section
#print axioms isogeny
end ThreeCubesResearch.UASection
