import AngularRootTransfer

/-! Rounded real roots near the double real intersection have an enlarged
integer recovery interval. The arithmetic progression supplies the exact level. -/
namespace ThreeCubesResearch.AngularRootEndpoint

open AngularRootTransfer

theorem near_double_slope (d b v δ t : ℝ) (dpos : 0<d) (bpos : 0≤b)
    (broot : 4*b^3=1) (low : b≤v) (high : v≤1) (width : v-b≤2*δ)
    (root : fiber d (-d*v) t=0) : |2*t-d| ≤ 3*d*Real.sqrt δ := by
  have vpos : 0≤v := bpos.trans low
  have dlt : 0≤δ := by linarith
  have b1 : b≤1 := low.trans high
  have bd : v^2+v*b+b^2 ≤ 3 := by
    nlinarith [mul_nonneg vpos (sub_nonneg.mpr high),
      mul_nonneg vpos (sub_nonneg.mpr b1),mul_nonneg bpos (sub_nonneg.mpr b1)]
  have cube : v^3-b^3 ≤ 6*δ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr bd)]
  have eq : 3*d*(2*t-d)^2=d^3*(4*v^3-1) := by
    dsimp [fiber] at root
    linear_combination 4*root
  have n : (2*t-d)^2 ≤ (3*d*Real.sqrt δ)^2 := by
    apply (mul_le_mul_iff_right₀ (show 0<3*d by positivity)).mp
    have sm := Real.sq_sqrt dlt
    have h : 4*v^3-1 ≤ 27*δ := by linarith
    calc
      3*d*(2*t-d)^2 = d^3*(4*v^3-1) := eq
      _ ≤ d^3*(27*δ) := by gcongr
      _ = (3*d)*(3*d*Real.sqrt δ)^2 := by ring_nf; rw [sm]
  exact (sq_le_sq.mp n).trans_eq (abs_of_nonneg (by positivity))

theorem integral_hit (d z x n : ℤ) (hd : 0<d) (hn : 2*|n|≤d)
    (hr : d∣z^3-n) (t : ℝ) (root : fiber (d:ℝ) z t=0)
    (near : (1+|2*t-d|)*|(x:ℝ)-t| ≤ 1/20) :
    x^3+(d-x)^3+z^3=n := by
  let e : ℝ := x-t
  have he : (1+|2*t-d|)*|e| ≤ 1/20 := near
  have tiny : |e|≤1 := by nlinarith [mul_nonneg (abs_nonneg (2*t-d)) (abs_nonneg e)]
  have error : |e| *|2*t-d+e|≤1/20 := calc
    _ ≤ |e| *(|2*t-d|+|e|) := mul_le_mul_of_nonneg_left (abs_add_le ..) (abs_nonneg _)
    _ ≤ |e| *(|2*t-d|+1) := by gcongr
    _ = (1+|2*t-d|)*|e| := by ring
    _ ≤ 1/20 := he
  have dR : (0:ℝ)<d := by exact_mod_cast hd
  have eq := translated (d:ℝ) z t e
  rw [root,sub_zero,show t+e=(x:ℝ) by dsimp [e]; ring] at eq
  have small : 2*|fiber d z x|<d := by
    have bound : 2*|fiber (d:ℝ) z x|<(d:ℝ) := by
      rw [eq,abs_mul,abs_mul,abs_mul,abs_of_pos dR]
      norm_num
      nlinarith [mul_nonneg (le_of_lt dR) (sub_nonneg.mpr error)]
    dsimp [fiber] at bound ⊢
    exact_mod_cast bound
  apply snap d z x n 0 hd hr (by intro j ne hj; have := abs_le.mp hj; omega)
  have := abs_sub (fiber d z x) n
  omega

end ThreeCubesResearch.AngularRootEndpoint

#print axioms ThreeCubesResearch.AngularRootEndpoint.near_double_slope
#print axioms ThreeCubesResearch.AngularRootEndpoint.integral_hit
