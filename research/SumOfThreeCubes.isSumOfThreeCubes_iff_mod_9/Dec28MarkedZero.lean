import Dec28MarkedHit

/-! An explicit scaled specialization covers the singular level zero. -/
namespace ThreeCubesResearch.CubicBalance

theorem zero_scaling {L B m : ℤ} {M : ℕ} (p : 0<L) (pm : 0<m) (bm : B<m) (dv : (M:ℤ)∣m) :
    Marked 0 L B M := by
  let a := L+2
  let Q := 27*a^6-9*a^3+1
  have u : 1≤a := by unfold a;omega
  have g : L<a := by unfold a;omega
  have h₁ : 1≤a^3 := one_le_pow₀ u
  have h₂ : a^3≤a^6 := pow_le_pow_right₀ u (by decide)
  have h₃ : L<a^3 := g.trans_le (by simpa using pow_le_pow_right₀ u (by decide : 1≤3))
  have h₄ : L<a^2 := g.trans_le (by simpa using pow_le_pow_right₀ u (by decide : 1≤2))
  have q : 18*a^6<Q := by unfold Q;omega
  have hi : L*(27*a^6)<3*a^2*Q := by
    have l := mul_lt_mul_of_pos_right h₄ (show 0<a^6 by positivity)
    have z := mul_lt_mul_of_pos_left q (show 0<a^2 by positivity)
    linarith only [l,z,show 0<a^8 by positivity]
  have fit : L*(9*a^3-1)<27*a^6 := by
    have l := mul_lt_mul_of_pos_right h₃ (show 0<a^3 by positivity)
    linarith only [l,p,show 0<a^6 by positivity]
  refine ⟨3*a^2*Q*m,27*a^6*m,3*a^3*Q*m,(1-3*a^3)*Q*m,?_,?_,?_,?_⟩
  · unfold Q;ring
  · exact bm.trans_le (le_mul_of_one_le_left pm.le (by omega))
  · rw [←mul_assoc]
    exact mul_lt_mul_of_pos_right hi pm
  rw [show 3*a^3*Q*m+(1-3*a^3)*Q*m=Q*m by ring]
  have sub : Q*m-27*a^6*m= -((9*a^3-1)*m) := by unfold Q;ring
  have pos := mul_pos (show 0<9*a^3-1 by omega) pm
  refine ⟨?_,?_,?_⟩
  · rw [sub,abs_neg,abs_of_pos pos,←mul_assoc]
    exact mul_lt_mul_of_pos_right fit pm
  · exact ne_of_lt (sub_neg.mp (by rw [sub];omega))
  exact Int.modEq_iff_dvd.mpr (dvd_sub (dvd_mul_of_dvd_right dv _) (dvd_mul_of_dvd_right dv _))

theorem zero_marked {L : ℤ} {M : ℕ} (p : 0<L) (hm : 0<M) (B : ℤ) : Marked 0 L B M := by
  have m : 1≤(M:ℤ) := by omega
  exact zero_scaling p (show 0<(M:ℤ)*(|B| +1) by positivity)
    (lt_of_lt_of_le (by have := le_abs_self B;omega : B < |B| +1)
      (le_mul_of_one_le_left (by positivity) m)) (dvd_mul_right ..)

#print axioms zero_marked

end ThreeCubesResearch.CubicBalance
