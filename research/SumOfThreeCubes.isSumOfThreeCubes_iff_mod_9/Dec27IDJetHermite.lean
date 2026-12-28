import Dec27IDJetGrow

/-! Uniform cubic Hermite interpolation, with a freely prescribed constant. -/

open Polynomial

namespace ThreeCubesResearch.IDJetGrow

theorem lifted {H : ℚ[X]} (h₀ : H.eval 0 ≠ 0)
    (hs : IsCoprime H (derivative H)) :
    ∃ A : ℚ[X], H^3 ∣ val H A := by
  obtain ⟨R, hr, hv⟩ := grow (Q := 1) (E := H) h₀ hs (dvd_refl H)
    (by simp) (by simp [val])
  obtain ⟨A, _, ha⟩ := grow h₀ hs (dvd_mul_right H H) hr hv
  exact ⟨A, by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using ha⟩

theorem correction {H A : ℚ[X]} (ha : H^3 ∣ val H A)
    (W : ℚ[X]) : H^3 ∣ val H (A+H^3*W) := by
  obtain ⟨U,hU⟩ := lift H A (H^3) W
  obtain ⟨T,hT⟩ := ha
  refine ⟨T + W*(3*X*A^2*(derivative H).comp (X*A^3)) + H^3*U, ?_⟩
  rw [hU,hT]
  ring

theorem hermite {H : ℚ[X]} (h₀ : H.eval 0 ≠ 0) (hd : H.natDegree ≠ 0)
    (hs : IsCoprime H (derivative H)) (c : ℚ) :
    ∃ Q : ℚ[X], H^3 ∣ H.comp (X*Q^3) ∧ Q.eval 0 = c ∧ Q.natDegree ≤ 3*H.natDegree := by
  obtain ⟨A,ha⟩ := lifted h₀ hs
  let R := A % H^3
  have hr : H^3 ∣ val H R := by
    have e : R = A+H^3*(-(A/(H^3))) := by
      dsimp [R]
      linear_combination EuclideanDomain.mod_add_div A (H^3)
    rw [e]
    exact correction ha _
  let b := (c-R.eval 0)/(H.eval 0)^3
  refine ⟨R+H^3*C b, correction hr _, ?_, ?_⟩
  · rw [eval_add,eval_mul,eval_pow,eval_C]
    dsimp [b]
    field_simp
    ring
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · have h := natDegree_mod_lt A (show (H^3).natDegree ≠ 0 by
          rw [natDegree_pow]
          omega)
      rw [natDegree_pow] at h
      exact h.le
    · exact (natDegree_mul_C_le _ _).trans (natDegree_pow _ _).le

#print axioms hermite
end ThreeCubesResearch.IDJetGrow
