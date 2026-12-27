import Dec27MxLift

/-! Unbounded integral choices of the remaining trace on each row. -/
namespace ThreeCubesResearch.GUCone.Approx

variable {N J z H t a G : ℤ}

theorem choose_a (hn : N≠0) (hj : J≠0) (hc : IsCoprime N J) (hz : IsCoprime J z)
    (v L : ℤ) : ∃ a : ℤ, L<a ∧ N∣a ∧ J∣a*z+v := by
  obtain ⟨i,k,e⟩ := hc.mul_left hz.symm
  let u := -i*N*v
  let d := N*J
  let b := |L|+|u|+1
  have hd : d≠0 := mul_ne_zero hn hj
  have hl : b≤d^2*b :=
    le_mul_of_one_le_left (by unfold b;positivity) (by have := sq_pos_of_ne_zero hd;omega)
  refine ⟨u+d^2*b,?_,?_,?_⟩
  · have h := neg_le_abs u
    have h' := le_abs_self L
    unfold b at hl ⊢
    omega
  · unfold u d
    exact ⟨-i*v+N*J^2*b,by ring⟩
  · unfold u d
    exact ⟨k*v+N^2*J*b*z,by linear_combination -v*e⟩

theorem large_trace (h : H*t=a^2+a*G+G^2) {B : ℤ} (ha : 2 * |H| * |B| + 1 < a) :
    B < |t| := by
  have hb : 0≤|H| * |B| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have ha1 : 1≤a := by linarith
  have ha2 : a≤a^2 := by nlinarith
  have he : 2*a≤4*(H*t) := by rw [h];nlinarith [sq_nonneg (a+2*G)]

  have hle := le_abs_self (H*t)
  rw [abs_mul] at hle
  have hlt : |H| * |B| < |H| * |t| := by linarith
  exact (le_abs_self B).trans_lt (lt_of_mul_lt_mul_left hlt (abs_nonneg H))

end ThreeCubesResearch.GUCone.Approx
