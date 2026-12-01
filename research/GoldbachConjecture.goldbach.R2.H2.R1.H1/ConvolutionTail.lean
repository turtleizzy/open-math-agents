import ConvolutionSums

namespace OMA.GoldbachMainTerm

open ArithmeticFunction Finset

/-- Reciprocal index, including the usual arithmetic-function value zero at zero. -/
noncomputable def reciprocalIndex : ArithmeticFunction ℝ := ⟨fun d => (d : ℝ)⁻¹, by simp⟩

theorem reciprocalIndex_mult : reciprocalIndex.IsMultiplicative := by
  constructor
  · simp [reciprocalIndex]
  · intro a b _
    change ((a*b : ℕ) : ℝ)⁻¹ = (a : ℝ)⁻¹ * (b : ℝ)⁻¹
    simp [mul_comm]

noncomputable def harmonicMoebius : ArithmeticFunction ℝ :=
  (moebius : ArithmeticFunction ℝ).pmul reciprocalIndex

theorem harmonicMoebius_apply (r : ℕ) :
    harmonicMoebius r = (moebius r : ℝ) / (r : ℝ) := by
  change (moebius r : ℝ) * (r : ℝ)⁻¹ = _
  rw [div_eq_mul_inv]

theorem harmonicMoebius_mult : harmonicMoebius.IsMultiplicative :=
  isMultiplicative_moebius.intCast.pmul reciprocalIndex_mult

noncomputable def tailFactor (n p : ℕ) : ℝ := if p ∣ n then 1 else -(p.totient : ℝ)⁻¹

/-- The signed kernel changes μ(r)/r into the local factors of the main term. -/
noncomputable def tailKernel (n : ℕ) : ArithmeticFunction ℝ :=
  reciprocalIndex.pmul (prodPrimeFactors (tailFactor n))

theorem tailKernel_mult (n : ℕ) : (tailKernel n).IsMultiplicative :=
  reciprocalIndex_mult.pmul (IsMultiplicative.prodPrimeFactors _)

theorem tailKernel_prime_power (n : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    tailKernel n (p^(k+1)) = (p : ℝ)⁻¹^(k+1) * tailFactor n p := by
  change ((p^(k+1) : ℕ) : ℝ)⁻¹ * prodPrimeFactors (tailFactor n) (p^(k+1)) = _
  rw [prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero), Nat.primeFactors_prime_pow (Nat.succ_ne_zero k) hp]
  simp

/-- The signed Dirichlet convolution used by the explicit analytic tail estimate. -/
theorem coefficient_tail_convolution (n : ℕ) :
    coefficient n = harmonicMoebius * tailKernel n := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ (coefficient_mult n) _
    (harmonicMoebius_mult.mul (tailKernel_mult n))).2
  intro p k hp
  cases k with
  | zero => simp [(coefficient_mult n).1,harmonicMoebius_mult.1,(tailKernel_mult n).1]
  | succ k =>
    have vanish (j : ℕ) : harmonicMoebius (p^(j+2)) = 0 := by
      simp [harmonicMoebius_apply, moebius_apply_prime_pow hp (show j+2 ≠ 0 by omega)]
    rw [convolve_linear_factor_power _ _ hp harmonicMoebius_mult.1 vanish,
      harmonicMoebius_apply, moebius_apply_prime hp]
    cases k with
    | zero =>
      rw [tailKernel_prime_power n hp, pow_zero, (tailKernel_mult n).1, pow_one, pow_one,
        coefficient_prime n hp]
      by_cases hpn : p ∣ n
      · simp [tailFactor,hpn,div_eq_mul_inv]
      · have hpp : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
        have hpm : (p : ℝ)-1 ≠ 0 := by
          have : (1:ℝ) < p := by exact_mod_cast hp.one_lt
          linarith
        simp only [tailFactor, hpn, if_false, Nat.totient_prime hp, Nat.cast_sub hp.one_le,
          Nat.cast_one, Int.cast_neg, Int.cast_one, mul_one]
        field_simp
        ring
    | succ j =>
      rw [coefficient_higher_power n hp, tailKernel_prime_power n hp, tailKernel_prime_power n hp]
      simp only [pow_succ, Int.cast_neg, Int.cast_one, div_eq_mul_inv]
      ring

/-- Signed-kernel form of the exact project main term for every integer cutoff. -/
theorem mainTerm_tail_convolution (n D : ℕ) :
    mainTerm n D = ∑ r ∈ Ioc 0 D, tailKernel n r *
      ((∑ j ∈ Ioc 0 (D/r), (moebius j : ℝ) / j * (-Real.log j)) -
        Real.log r * ∑ j ∈ Ioc 0 (D/r), (moebius j : ℝ) / j) := by
  unfold mainTerm
  rw [coefficient_tail_convolution n, mul_comm harmonicMoebius]
  simpa only [harmonicMoebius_apply] using sum_logged_convolution (tailKernel n) harmonicMoebius D

/-- The logarithm retains the real ratio D/r. Only the upper index of summation is floored. -/
noncomputable def smoothedHarmonicMoebius (D r : ℕ) : ℝ :=
  ∑ j ∈ Ioc 0 (D/r), (moebius j : ℝ) / j * Real.log ((D : ℝ) / ((r : ℝ) * j))

theorem mainTerm_tail_smoothed (n D : ℕ) :
    mainTerm n D = ∑ r ∈ Ioc 0 D, tailKernel n r *
      (smoothedHarmonicMoebius D r -
        Real.log D * ∑ j ∈ Ioc 0 (D/r), (moebius j : ℝ) / j) := by
  rw [mainTerm_tail_convolution]
  apply sum_congr rfl
  intro r hr
  congr 1
  unfold smoothedHarmonicMoebius
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  have hrp := (mem_Ioc.mp hr).1
  have hDp := hrp.trans_le (mem_Ioc.mp hr).2
  have hjp := (mem_Ioc.mp hj).1
  have hj' : (j:ℝ) ≠ 0 := by exact_mod_cast hjp.ne'
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hrp.ne'
  rw [Real.log_div (by exact_mod_cast hDp.ne') (mul_ne_zero hr' hj'), Real.log_mul hr' hj']
  ring

end OMA.GoldbachMainTerm
