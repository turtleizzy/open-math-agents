import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace ThreeCubesResearch.Dec26AnalyticNormCoordinateLocal

/-- One seed and one quadratic parameter give a unit coordinate at seven.
A zero cube-sum residual is smooth at the local pair (1,-1). -/
theorem unit_seven : ∀ m : ZMod 7, ∃ h u : ZMod 7,
    let a := 5*(h^3-m)
    let A := 2*a+h^2+h+1
    let t := a^2-a*A+A^2+m*(2*h+1)
    let v := t^3+m
    let c := t^4-8*m*t
    let z := (c+3*u^2)*(4*v)^5
    4*v*z = c+3*u^2 ∧
      (m = 0 → h = 0) ∧ u ≠ 0 ∧ z ≠ 0 ∧ v ≠ 0 ∧ v ≠ 3 ∧ v ≠ 4 ∧
      z^3+m ≠ 3 ∧ z^3+m ≠ 4 := by
  decide

/-- For an even seed and an odd parameter after dividing by four, the
constant-offset formula clears without any rational division. -/
theorem even_seed (m t w : ℤ) :
    (2*t)^4 - 8*m*(2*t) + 3*(4*w)^2 = 16*(t^4 - m*t + 3*w^2) := by
  ring

theorem odd_normalized_coordinate : ∀ m t w : ZMod 2, m = 1 → w = 1 →
    t^4 - m*t + 3*w^2 = 1 := by decide

theorem one_factor_three : ∀ c : ZMod 3, ∃ u : ZMod 3, c+u^2 ≠ 0 := by decide

theorem two_in_residual : ∀ m t w z : ZMod 8,
    m^2 = 1 → w^2 = 1 → m*z = 4*t^4-4*m*t+3*w^2 → z^3+m = 4 := by
  decide

/-- The statistic tested by the larger sieve is an actual square at each
integer triple, including when the two companions have opposite signs. -/
theorem square_on_progression (n x y r k : ℤ)
    (h : x^3+y^3+(r+(x+y)*k)^3=n) :
    3*(x+y)*(4*(n-(r+(x+y)*k)^3)-(x+y)^3)=(3*(x+y)*(x-y))^2 := by
  rw [← h]
  ring

theorem norm_bound (x y : ℤ) :
    x^2 ≤ 2*(x^2-x*y+y^2) ∧ y^2 ≤ 2*(x^2-x*y+y^2) := by
  constructor <;> nlinarith [sq_nonneg (x-y), sq_nonneg x, sq_nonneg y]

#print axioms unit_seven
#print axioms even_seed
#print axioms odd_normalized_coordinate
#print axioms one_factor_three
#print axioms two_in_residual
#print axioms square_on_progression
#print axioms norm_bound

end ThreeCubesResearch.Dec26AnalyticNormCoordinateLocal
