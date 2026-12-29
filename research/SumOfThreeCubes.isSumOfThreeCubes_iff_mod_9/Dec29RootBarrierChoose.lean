import Dec29RootBarrierGrowth

/-! Choosing the prime power so that the loss in the logarithmic window remains smaller than it. -/
namespace ThreeCubesResearch.RootBarrier

theorem pick (F Z : ℤ) (E W N d p : ℕ) (hp : 1< p) :
    ∃ t : ℕ, N < p^t ∧ Z<(↑(p^t:ℕ):ℤ) ∧
      ∀ r : ℕ, r≤1+3*E*(W*(t+1)) → F*(r:ℤ)^d<(↑(p^t:ℕ):ℤ) := by
  let R := 1+3*E*W
  let P := F.natAbs*R^d
  obtain ⟨t,u⟩ := larger_exp (N+Z.natAbs+P) d p hp
  have v := (Nat.le_mul_of_pos_right (N+Z.natAbs+P) (by positivity : 0<(t+1)^d)).trans_lt u
  refine ⟨t, by omega, by omega, fun r hr => ?_⟩
  have y : r≤ R*(t+1) := by
    unfold R
    nlinarith
  have b : F.natAbs*r^d< p^t := by
    calc
      _ ≤ F.natAbs*(R*(t+1))^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left y _)
      _ = P*(t+1)^d := by unfold P;rw [mul_pow,mul_assoc]
      _ < _ := lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) u
  have e : (F.natAbs:ℤ)*(r:ℤ)^d<(↑(p^t:ℕ):ℤ) := by exact_mod_cast b
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by omega) (by positivity)) e

#print axioms pick

end ThreeCubesResearch.RootBarrier
