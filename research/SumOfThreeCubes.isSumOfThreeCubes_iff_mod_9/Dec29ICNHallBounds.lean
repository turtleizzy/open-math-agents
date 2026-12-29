import Dec29ICNHallLift

/-! Uniform, effective height and level bounds for the two signs. -/
namespace ThreeCubesResearch.ICN.Hall

variable (p : Bool) (j : ℤ)

theorem T_bounds (hj : 0 ≤ j) :
    12*j+2 ≤ T p j ∧ T p j ≤ 12*j+8 ∧ 2*arg p j ≤ T p j ∧ T p j ≤ 4*arg p j := by
  cases p <;> simp [T, width, arg] <;> omega

theorem AB_bounds (hj : 0 ≤ j) :
    (512*T p j^24 ≤ 9*A p j ∧ 9*A p j ≤ 2295*T p j^24) ∧
    (32*T p j^18 ≤ 3*B p j ∧ 3*B p j ≤ 87*T p j^18) := by
  have ht : 1 ≤ T p j := by have := (T_bounds p j hj).1; omega
  have p6 : 1 ≤ T p j^6 := one_le_pow₀ ht
  have p12 := pow_le_pow_right₀ ht (show 6 ≤ 12 by decide)
  have p18 := pow_le_pow_right₀ ht (show 12 ≤ 18 by decide)
  have p24 := pow_le_pow_right₀ ht (show 18 ≤ 24 by decide)
  rw [← (clear p j).1, ← (clear p j).2]
  unfold R S
  constructor <;> constructor <;> linarith only [p6,p12,p18,p24]

theorem weight (hj : 0 ≤ j) :
    14*T p j^25 ≤ arg p j * A p j ∧ arg p j * A p j ≤ 128*T p j^25 := by
  obtain ⟨ht,_,h2,h4⟩ := T_bounds p j hj
  have h0 : 0 ≤ T p j := by omega
  have hA := (AB_bounds p j hj).1
  have a0 : 0 ≤ A p j := by linarith [pow_nonneg h0 24]
  have ml := mul_le_mul_of_nonneg_left hA.1 h0
  have mh := mul_le_mul_of_nonneg_left hA.2 h0
  have u := mul_le_mul_of_nonneg_right h2 a0
  have v := mul_le_mul_of_nonneg_right h4 a0
  have w := pow_nonneg h0 25
  constructor <;> linarith only [ml,mh,u,v,w]

theorem bounds (hj : 0 ≤ j) :
    14*T p j^25 ≤ |X p j| ∧ |X p j| ≤ 130*T p j^25 ∧
    |Y p j| ≤ |X p j| ∧ 10*T p j^18 ≤ |Z p j| ∧ |Z p j| ≤ 58*T p j^18 := by
  have ht : 1 ≤ T p j := by have := (T_bounds p j hj).1; omega
  have m := weight p j hj
  have b := (AB_bounds p j hj).2
  have p4 := one_le_pow₀ (n := 4) ht
  have p18 := one_le_pow₀ (n := 18) ht
  have p25 := pow_le_pow_right₀ ht (show 4 ≤ 25 by decide)
  cases p <;> simp only [X, Y, Z, Bool.false_eq_true, ↓reduceIte, abs_eq_max_neg] <;> omega

theorem size (hj : 0 ≤ j) :
    T p j^6 ≤ |level p j| ∧ |level p j| ≤ 21*T p j^6 ∧
      (if p then 0 < level p j else level p j < 0) := by
  have ht : 1 ≤ T p j := by have := (T_bounds p j hj).1; omega
  have h := one_le_pow₀ (n := 6) ht
  cases p <;> simp only [level, T, width, arg, Bool.false_eq_true, ↓reduceIte,
    mul_pow, abs_eq_max_neg] at h ⊢ <;> omega

#print axioms T_bounds
#print axioms AB_bounds
#print axioms weight
#print axioms bounds
#print axioms size
end ThreeCubesResearch.ICN.Hall
