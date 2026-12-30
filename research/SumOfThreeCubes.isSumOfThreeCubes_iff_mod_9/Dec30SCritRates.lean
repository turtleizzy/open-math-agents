import Dec30SCritWeights

/-! The explicit rates cover all three switching costs at once. -/
namespace ThreeCubesResearch.SCrit.Dyadic
open _root_.ThreeCubesResearch.SCrit.Count

variable {n : ℕ}

theorem dim_supply (h : 16 ≤ n) :
    2 * dim n = supply n * 2^(n^2+1-4*n) := by
  unfold dim supply
  rw [← pow_add, Nat.add_sub_of_le (by nlinarith : 4*n ≤ n^2+1),pow_succ 2 (n^2),mul_comm]

theorem low_supply (h : 16 ≤ n) :
    4 * supply n * 2^(n^2-4*n-5) = low n := by
  unfold low supply
  rw [mul_assoc,← pow_add,mul_comm,← Nat.pow_add 2 _ 2,
    show 4*n+(n^2-4*n-5)+2 = n^2-3 by
      have : 4*n+5 ≤ n^2 := by nlinarith
      omega]

theorem price (h : 16 ≤ n) :
    Price (sizes n h) (dim n) (target n) (target (n^2)) := by
  constructor
  · exact light_cost (dim_low h) (light_exponent h)
  · intro y
    apply scale (a:=0) (b:=4)
    · change dim n * 2^0 ≤ (low n + 1 - weak n) * 2^4
      rw [dim_low h]
      have := weak_low h
      omega
    · exact (sizes n h).t_le
    · simpa [sizes] using weak_exponent h
  · intro y
    apply scale (a:=0) (b:=n^2+1-4*n)
    · change dim n * 2^0 ≤ (supply n + 1 - strong n) * 2^(n^2+1-4*n)
      have l := Nat.mul_le_mul_right (2^(n^2+1-4*n))
        (show supply n ≤ 2*(supply n+1-strong n) by have := strong_supply h; omega)
      rw [← dim_supply h, mul_assoc] at l
      simp only [pow_zero,mul_one]
      exact Nat.le_of_mul_le_mul_left l (by decide)
    · exact (sizes n h).j_le
    · simpa [sizes] using strong_exponent h
  · nth_rw 2 [show 2^dim n = 2^dim n * (2:ℕ)^0 by simp]
    apply scale (a:=n^2-4*n-5) (b:=0)
    · change (supply n + del n) * 2^(n^2-4*n-5) ≤ (low n + 1 - del n)*2^0
      have l := Nat.mul_le_mul_right (2^(n^2-4*n-5))
        (show 2*(supply n + del n) ≤ 4*supply n by have := del_supply h; omega)
      rw [low_supply h,mul_assoc] at l
      have a := weak_low h
      have b := del_weak n
      omega
    · exact (sizes n h).k_le
    · simpa [sizes] using reverse_exponent h

theorem weak_weight (h : 16 ≤ n) :
    64 * threshold (n^2)^3 ≤ (2:ℤ)^(n^2 * weak n) := by
  unfold threshold weak
  rw [← pow_mul,show (64:ℤ)=2^6 by decide,← pow_add]
  apply pow_le_pow_right₀ (by decide)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  ring_nf
  omega

theorem strong_weight (h : 16 ≤ n) :
    threshold (n^2) ≤ (2:ℤ)^(n^2 * strong n) * (threshold n-1) := by
  have l : (2:ℤ) ≤ threshold n := by
    unfold threshold
    simpa using pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2)
      (show 1 ≤ n^4 from Nat.one_le_pow _ _ (by omega))
  apply le_trans _ (le_mul_of_one_le_right (by positivity : (0:ℤ) ≤ 2^(n^2*strong n)) (by omega : 1 ≤ threshold n-1))
  unfold threshold strong
  apply pow_le_pow_right₀ (by decide)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  ring_nf
  omega

theorem reverse_weight (h : 16 ≤ n) :
    (2:ℤ)^((n^2+n)*del n) < threshold n := by
  unfold threshold del
  apply pow_lt_pow_right₀ (by decide)
  rw [Nat.mul_sub]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  ring_nf
  omega

#print axioms price
#print axioms weak_weight
#print axioms strong_weight
#print axioms reverse_weight

end ThreeCubesResearch.SCrit.Dyadic
