import Mathlib.Tactic

/-! Algebraic maps from the auxiliary curve for a quadratic third coordinate.
The differential formulas use v' = -2 a³ t⁵ / v² on the affine chart.
The complex-multiplication argument for the converse is in the accompanying note. -/

namespace ThreeCubesResearch.QuadraticThirdMonomial

variable {K : Type*} [Field K] {a n t v : K}

theorem elliptic_first (h : v^3+a^3*t^6=n) :
    (a^3*t^3)^2=(-a*v)^3+a^3*n := by
  linear_combination a^3*h

theorem elliptic_second (h : v^3+a^3*t^6=n) (ht : t≠0) :
    (n^2/t^3)^2=(n*v/t^2)^3+(a*n)^3 := by
  field_simp
  linear_combination -n^3*h

theorem elliptic_third (h : v^3+a^3*t^6=n) (ht : t≠0) :
    ((v/t)^3+2*a^3*t^3)^2=((v/t)^2)^3+4*a^3*n := by
  field_simp
  linear_combination 4*a^3*t^6*h

theorem base (h : v^3+a^3*t^6=n) : (a*t^2)^3+v^3=n := by
  linear_combination h

theorem differentials (h : v^3+a^3*t^6=n) :
    let w := -2*a^3*t^5
    t*w-2*v^3 = -2*n ∧ t*w-v^3 = -(n+a^3*t^6) := by
  dsimp
  constructor
  · linear_combination -2*h
  · linear_combination -h

theorem twice_cube (m s : ℤ) :
    (m+6*m*s^3)^3+(m-6*m*s^3)^3+(-6*m*s^2)^3=2*m^3 := by ring

end ThreeCubesResearch.QuadraticThirdMonomial
