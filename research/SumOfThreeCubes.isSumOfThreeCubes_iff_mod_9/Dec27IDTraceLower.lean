import Dec27IDTraceNorm

/-! Lower bound on the quadratic norm of a rational source. -/
namespace ThreeCubesResearch.IDTraceNorm

variable {x y z n S h : ℤ}

theorem nonneg (x y z : ℤ) : 0 ≤ Q x y z := by
  unfold Q
  nlinarith [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]

theorem trace_sq (x y z : ℤ) :
    (9*F x y z-(x+y+z)^3-6*(x+y+z)*Q x y z)^2 ≤ 4*Q x y z^3 := by
  unfold F Q
  have r := sq_nonneg ((x-y)*(y-z)*(z-x))
  linear_combination 27 * r

theorem Source.deviation (s : Source x y z n S h)
    (hq : Q x y z ≤ h^2 * (|S|+1)^2) :
    h^2 * |9*n-S^3| ≤ 8*(|S|+1)*Q x y z := by
  have q := nonneg x y z
  have hpos := s.pos
  have e := trace_sq x y z
  rw [s.cubes,s.sum] at e
  have a : |9*(n*h^3)-(h*S)^3-6*(h*S)*Q x y z| ≤ 2*h*(|S|+1)*Q x y z := by
    apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
    rw [sq_abs]
    apply e.trans
    linear_combination 4*(Q x y z)^2 * hq
  have b := abs_add_le (9*(n*h^3)-(h*S)^3-6*(h*S)*Q x y z)
    (6*(h*S)*Q x y z)
  rw [sub_add_cancel, show 9*(n*h^3)-(h*S)^3=h^3*(9*n-S^3) by ring,
      abs_mul,abs_of_pos (by positivity : 0<h^3), abs_mul  (6*(h*S)),
      abs_mul (6:ℤ), abs_mul h S, abs_of_pos hpos,
      abs_of_nonneg q,abs_of_pos (by decide : (0:ℤ)<6)] at b
  apply le_of_mul_le_mul_left _ hpos
  rw [show 9*(n*h^3)-(h*S)^3=h^3*(9*n-S^3) by ring] at a
  linear_combination b+a+6*h*q

theorem cube_add {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b)^3 ≤ 4*(a^3+b^3) := by
  have e := mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b))
  linear_combination 3 * e

theorem Source.lower (s : Source x y z n S h) (hne : S^3 ≠ 9*n) :
    h^2*(|S|+1)^2 ≤ 32*(9*|n|+2)*Q x y z := by
  have e : 1 ≤ |9*n-S^3| := by
    have := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
    omega
  have a := abs_add_le (9*n) (-(9*n-S^3))
  rw [show 9*n + -(9*n-S^3)=S^3 by ring,abs_neg,abs_pow,abs_mul,
    abs_of_pos (by decide : (0:ℤ)<9)] at a
  have c : (|S|+1)^3 ≤ 4*(9*|n|+2)*|9*n-S^3| := by
    have t := cube_add (abs_nonneg S) (by decide : (0:ℤ) ≤ 1)
    linear_combination t+4*a+4*(9*|n|+1)*e
  rcases le_total (Q x y z) (h^2*(|S|+1)^2) with hq|hq
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < |S|+1)
    linear_combination h^2*c+4*(9*|n|+2)*s.deviation hq
  · exact hq.trans (le_mul_of_one_le_left (nonneg x y z) (by linarith [abs_nonneg n]))

#print axioms Source.lower
end ThreeCubesResearch.IDTraceNorm
