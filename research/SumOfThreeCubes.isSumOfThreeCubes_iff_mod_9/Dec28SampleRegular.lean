import Dec28SampleRoots

/-! Both interpolation blocks have full rank at the normalized levels. -/
namespace ThreeCubesResearch.SampleHeight

open CubicBalance CubicBalance.SkewAlgebra NormGrid

structure Regular (x : ℚ) : Prop where
  e0 : E₀ x ≠ 0
  e3 : E₃ x ≠ 0
  lo : (low x).det≠0
  hi : (high x).det≠0

variable {n k C D : ℤ} {U : Vec ℤ} {P : ℕ}

theorem very_small (s : Seed n P k C D U) : |(n:ℚ)/k^3| < 1/100 := by
  have hh := s.chart.big
  have b : 80*(|(n:ℚ)| +2)<k := by exact_mod_cast hh
  have pk : (160:ℚ)<k := by linarith [abs_nonneg (n:ℚ)]
  have h : (0:ℚ)<k := by linarith
  rw [abs_div,abs_of_pos (pow_pos h 3),div_lt_div_iff₀ (by positivity) (by norm_num)]
  have l : (2:ℚ)≤(k:ℚ)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right l h.le,abs_nonneg (n:ℚ)]

theorem regular (s : Seed n P k C D U) (hn : n≠0) : Regular ((n:ℚ)/k^3) := by
  let x := (n:ℚ)/k^3
  have pk : 160<k := by linarith [s.chart.big,abs_nonneg n]
  have kn : (k:ℚ)≠0 := by exact_mod_cast (show k≠0 by omega)
  have nx : x≠0 := div_ne_zero (by exact_mod_cast hn) (pow_ne_zero 3 kn)
  have h : |x| <1/100 := very_small s
  obtain ⟨l,r⟩ := abs_lt.mp h
  have xa : 0<a x := by unfold a;linarith
  have xu : 0<u x := by unfold u;positivity
  have xv : 0<v x := by unfold v;nlinarith
  have xb : x-1≠0 := by linarith
  have xp : 0<alpha x := mul_pos xu xv
  have cop := s.safe.mark.cop
  have xt : ten x≠0 := ten_ne cop pk
  have xf : five x≠0 := five_ne cop pk
  change Regular x
  refine ⟨pow_ne_zero 2 xp.ne',?_,?_,?_⟩
  · unfold E₃;positivity
  · rw [low_det];positivity
  rw [high_det];positivity

#print axioms regular

end ThreeCubesResearch.SampleHeight
