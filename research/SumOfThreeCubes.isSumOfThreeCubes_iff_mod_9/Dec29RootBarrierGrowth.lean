import Dec29RootBarrierPrime

/-! A logarithmic number of multiples suffices, with room to spare in any strict exponent inequality. -/
namespace ThreeCubesResearch.RootBarrier

theorem window_size (R : ℤ) (M p l : ℕ) :
    ∃ W : ℕ, ∀ t : ℕ, R*(↑(M*(p^t)^l:ℕ):ℤ)^5 < (2:ℤ)^(W*(t+1)) := by
  let Z := (R*(M:ℤ)^5).natAbs
  let W := Z+p*l*5
  refine ⟨W, fun t => ?_⟩
  have c : (R*(M:ℤ)^5) < (2:ℤ)^W := by
    have d : Z < 2^W := lt_of_le_of_lt (by unfold W;omega) Nat.lt_two_pow_self
    have u : (Z:ℤ)<(2:ℤ)^W := by exact_mod_cast d
    exact lt_of_le_of_lt (by unfold Z;omega) u
  have v : ((p^t)^l)^5 ≤ (2:ℕ)^(W*t) := by
    calc
      _ ≤ (((2^p)^t)^l)^5 := by
        exact Nat.pow_le_pow_left (Nat.pow_le_pow_left
          (Nat.pow_le_pow_left Nat.lt_two_pow_self.le t) l) 5
      _ = 2^(p*l*5*t) := by simp only [←pow_mul];congr 1;ring
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by unfold W;omega))
  have h : (((p:ℤ)^t)^l)^5 ≤ (2:ℤ)^(W*t) := by exact_mod_cast v
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,mul_pow,←mul_assoc,
      mul_add,mul_one,pow_add,mul_comm ((2:ℤ)^(W*t))]
  by_cases a : 0≤ R
  · exact (mul_le_mul_of_nonneg_left h (by positivity : 0≤ R*(M:ℤ)^5)).trans_lt
      (mul_lt_mul_of_pos_right c (by positivity))
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge a) (by positivity)) (by positivity)) (by positivity)

#print axioms window_size

end ThreeCubesResearch.RootBarrier
