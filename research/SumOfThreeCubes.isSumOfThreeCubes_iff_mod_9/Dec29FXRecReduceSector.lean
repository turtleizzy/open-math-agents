import Dec29FXRecSector

/-! An explicit smallness hypothesis forces exact reduction.
This avoids a separate size bound on X. -/

namespace ThreeCubesResearch.FX.Rec

variable {A U V n Y d X Z : ℤ}

def Radius (n Y A U : ℤ) : ℤ :=
  |27*n| + |A^3| + |U^3| + |9*A*U*Y| + |3*A*U|

theorem reduce_aux (e : (3*Y)^3-V^3 = 27*n-A^3-U^3-3*A*U*V)
    (b : Radius n Y A U < 6*Y^2) : 3*Y = V := by
  have q : |27*n-A^3-U^3-9*A*U*Y|+|3*A*U| < 6*Y^2 := by
    unfold Radius at b
    linarith [abs_sub (27*n) (A^3),abs_sub (27*n-A^3) (U^3),
      abs_sub (27*n-A^3-U^3) (9*A*U*Y)]
  have m : |(3*Y)^2+3*Y*V+V^2-3*A*U|+|3*A*U| ≥ 6*Y^2 := by
    have r := le_abs_self ((3*Y)^2+3*Y*V+V^2-3*A*U)
    nlinarith only [r,le_abs_self (3*A*U),sq_nonneg (3*Y+2*V),sq_nonneg Y]
  by_contra h
  have v : 1 ≤ |3*Y-V| := abs_pos.mpr (sub_ne_zero.mpr h)
  have z : (3*Y-V)*((3*Y)^2+3*Y*V+V^2-3*A*U)=27*n-A^3-U^3-9*A*U*Y := by
    linear_combination e
  rw [←z,abs_mul] at q
  linarith [mul_le_mul_of_nonneg_right v (abs_nonneg ((3*Y)^2+3*Y*V+V^2-3*A*U))]

theorem reduce_sector (e : Y^3-n=d*norm X Z)
    (b : Radius n Y (X+Z-d) (X+Z-d-3*Z) < 6*Y^2) :
    ∃ a u : ℤ, X=Y+a ∧ Z=a-u ∧ d=Y-a-u ∧ X+Z-d=3*a ∧
      n=a^3+u^3+3*a*u*Y := by
  have f : 3*Y = 3*X-(X+Z-d) := by
    apply reduce_aux _ b
    unfold norm at e
    linear_combination 27*e
  have xd : X=Y+(X-Y) := by omega
  have zd : Z=(X-Y)-(X-Y-Z) := by omega
  have dd : d=Y-(X-Y)-(X-Y-Z) := by omega
  refine ⟨X-Y,X-Y-Z,xd,zd,dd,by omega,?_⟩
  rw [dd,xd,zd] at e
  linear_combination identity Y (X-Y) (X-Y-Z) - e

#print axioms reduce_aux
#print axioms reduce_sector

end ThreeCubesResearch.FX.Rec
