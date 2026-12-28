import Dec28MarkedDilate

/-! A small transverse component controls the height at the same real ratio. -/
namespace ThreeCubesResearch.CubicBalance

variable {K H E L : ℤ}

theorem fit_high (p : 0<L) (pk : 0<K) (ph : 0<H)
    (f : Near (L+1) (64*H*E) (K^3)) (s : (2*L^2)^2*E^2≤H) :
    L*K^2<16*H ∧ Near L (64*H*E) (K^3) := by
  have q : 2≤L+1 := by omega
  have ab := abs_nonneg (64*H*E-K^3)
  have m := (mul_le_mul_of_nonneg_right q ab).trans_lt f.bound
  have t := (mul_le_mul_of_nonneg_right (show L≤L+1 by omega) ab).trans_lt f.bound
  have lo := le_abs_self (64*H*E-K^3)
  have hi := neg_le_abs (64*H*E-K^3)
  have up : K^3<128*H*E := by linarith only [m,hi]
  have left := pow_lt_pow_left₀ up (by positivity) (by decide : (2:ℕ)≠0)
  have w : 4*L^3*E^2≤H := by
    have b := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (show 1≤L by omega)
      (by decide : 3≤4)) (sq_nonneg E)
    linarith only [s,b]
  refine ⟨?_,lt_of_le_of_lt (mul_le_mul_of_nonneg_left lo p.le) t,?_⟩
  · by_contra! bad
    have le := pow_le_pow_left₀ (by positivity) bad 3
    have a := mul_lt_mul_of_pos_left left (show 0<L^3 by positivity)
    have b := mul_le_mul_of_nonneg_left w (sq_nonneg H)
    linarith only [le,a,b]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith only [hi]) p.le) t

#print axioms fit_high

end ThreeCubesResearch.CubicBalance
