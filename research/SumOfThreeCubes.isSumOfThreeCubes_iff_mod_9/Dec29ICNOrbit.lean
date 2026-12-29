import Dec29ICNDelta

/-! A fixed unit orbit through every residue class above three modulo nine. -/
namespace ThreeCubesResearch.ICN.Tensor.Wild

theorem difference (i k m : ℕ) :
    ∃ w : ℤ, F (triple (i+m*3^k)) - F (triple i) =
      (3:ℤ)^(k+2)*((m:ℤ)*slope k + 3*w) := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨z,hz⟩ := delta (i+m*3^k) k
    refine ⟨w+z, ?_⟩
    rw [level, level] at hw
    rw [Nat.succ_mul, ← Nat.add_assoc, level, level, hz, Nat.cast_succ]
    rw [show (3:ℤ)^(k+2) = 3^(k+1)*3 by ring] at hw ⊢
    linear_combination hw

private theorem up (i r k : ℕ) (h : 3^k ∣ r) :
    (3:ℤ)^(k+1+2) ∣ F (triple (i+r)) - F (triple i) ↔ 3^(k+1) ∣ r := by
  obtain ⟨m, rfl⟩ := h
  obtain ⟨w,hw⟩ := difference i k m
  rw [Nat.mul_comm (3^k) m, hw, Nat.mul_comm m (3^k), pow_succ (3:ℕ) k,
    mul_dvd_mul_iff_left (by positivity : (3:ℕ)^k ≠ 0),
    show (3:ℤ)^(k+1+2) = 3^(k+2)*3 by ring,
    mul_dvd_mul_iff_left (by positivity : (3:ℤ)^(k+2) ≠ 0)]
  unfold slope
  split <;> omega

/-- For a displacement by r steps, the output gains exactly two digits at three. -/
theorem isometry (i r k : ℕ) :
    (3:ℤ)^(k+2) ∣ F (triple (i+r)) - F (triple i) ↔ 3^k ∣ r := by
  induction k with
  | zero =>
    obtain ⟨w,hw⟩ := difference i 0 r
    simp only [pow_zero, mul_one] at hw ⊢
    rw [hw]
    exact iff_of_true (dvd_mul_right _ _) (one_dvd _)
  | succ k ih =>
    by_cases h : 3^k ∣ r
    · exact up i r k h
    · apply iff_of_false
      · intro hh
        exact h (ih.mp (dvd_trans (pow_dvd_pow _ (by omega)) hh))
      · exact fun hh => h (dvd_trans (pow_dvd_pow _ (by omega)) hh)

private theorem digit (k : ℕ) (z : ℤ) :
    ∃ m : ℕ, m < 3 ∧ (3:ℤ) ∣ z - (m:ℤ)*slope k := by
  unfold slope
  split
  · exact ⟨((2*z)%3).toNat, by omega, by omega⟩
  · exact ⟨(z%3).toNat, by omega, by omega⟩

/-- A constructive lifting statement for a single sequence of integer triples. -/
theorem cover (n : ℤ) (hn : 9 ∣ n-3) (k : ℕ) :
    ∃ j : ℕ, j < 3^k ∧ (3:ℤ)^(k+2) ∣ n - F (triple j) := by
  induction k with
  | zero => exact ⟨0, by decide, by rw [level, value_zero]; simpa using hn⟩
  | succ k ih =>
    obtain ⟨i,hi,z,hz⟩ := ih
    obtain ⟨m,hm,w,hw⟩ := digit k z
    obtain ⟨t,ht⟩ := difference i k m
    refine ⟨i+m*3^k, ?_, w-t, ?_⟩
    · have h₁ := Nat.mul_le_mul_right (3^k) (show m ≤ 2 by omega)
      rw [pow_succ]
      omega
    rw [show (3:ℤ)^(k+1+2) = 3^(k+2)*3 by ring]
    linear_combination hz - ht + (3:ℤ)^(k+2)*hw

#print axioms difference
#print axioms isometry
#print axioms cover
end ThreeCubesResearch.ICN.Tensor.Wild
