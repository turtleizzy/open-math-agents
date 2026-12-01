import Mathlib

namespace OMA.GoldbachMainTerm

open ArithmeticFunction Finset

/-- The coefficient of the project's truncated main term, before multiplying by the logarithm. -/
noncomputable def coefficient (n : ℕ) : ArithmeticFunction ℝ where
  toFun d := if d.Coprime n then (moebius d : ℝ) / (d.totient : ℝ) else 0
  map_zero' := by simp

theorem coefficient_apply (n d : ℕ) :
    coefficient n d = if d.Coprime n then (moebius d : ℝ) / (d.totient : ℝ) else 0 := rfl

theorem coefficient_mult (n : ℕ) : (coefficient n).IsMultiplicative := by
  constructor
  · simp [coefficient_apply]
  · intro x y h
    simp only [coefficient_apply, Nat.coprime_mul_iff_left, Nat.totient_mul h, Nat.cast_mul,
      isMultiplicative_moebius.2 h, Int.cast_mul]
    split_ifs <;> first | contradiction | (exfalso; tauto) | ring

/-- Completely multiplicative extension of a prescribed weight on primes. -/
noncomputable def primeWeight (v : ℕ → ℝ) : ArithmeticFunction ℝ where
  toFun d := if d=0 then 0 else (d.primeFactorsList.map v).prod
  map_zero' := by simp

theorem primeWeight_mult (v : ℕ → ℝ) : (primeWeight v).IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr
  constructor
  · simp [primeWeight]
  · intro x y hx hy _
    change (if x*y=0 then 0 else _) = (if x=0 then 0 else _) * (if y=0 then 0 else _)
    simpa [hx,hy] using ((Nat.perm_primeFactorsList_mul hx hy).map v).prod_eq

theorem primeWeight_pow (v : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    primeWeight v (p^k) = v p ^ k := by
  change (if p^k=0 then 0 else _) = _
  simp [hp.ne_zero, hp.primeFactorsList_pow]

theorem coefficient_prime (n : ℕ) {p : ℕ} (hp : p.Prime) :
    coefficient n p = if p ∣ n then 0 else -((p.totient : ℝ)⁻¹) := by
  simp [coefficient_apply, hp.coprime_iff_not_dvd, moebius_apply_prime hp, div_eq_mul_inv]

theorem coefficient_higher_power (n : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    coefficient n (p^(k+2)) = 0 := by
  simp [coefficient_apply,moebius_apply_prime_pow hp (show k+2 ≠ 0 by omega)]

/-- Convolution at a prime power when the first local factor is linear. -/
theorem convolve_linear_factor_power (f g : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime)
    (fone : f 1 = 1) (fvanish : ∀ j : ℕ, f (p^(j+2)) = 0) (k : ℕ) :
    (f * g) (p^(k+1)) = g (p^(k+1)) + f p * g (p^k) := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a c => f a * g c),
    Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ', Finset.sum_range_succ']
  have hzero : (∑ j ∈ range k, f (p^(j+2)) * g (p^(k+1) / p^(j+2))) = 0 := by
    apply sum_eq_zero
    intro j _
    rw [fvanish,zero_mul]
  rw [hzero]
  simp [pow_succ, hp.pos, fone, add_comm]

theorem coefficient_convolve_power (b : ℕ) (g : ArithmeticFunction ℝ) {p : ℕ}
    (hp : p.Prime) (k : ℕ) :
    (coefficient b * g) (p^(k+1)) = g (p^(k+1)) + coefficient b p * g (p^k) :=
  convolve_linear_factor_power _ g hp (coefficient_mult b).1 (coefficient_higher_power b hp) k

/-- A prime contributes to the positive convolution exactly when it divides the new modulus
and was absent from the old modulus. -/
noncomputable def extraWeight (b n p : ℕ) : ℝ :=
  if p ∣ n ∧ ¬ p ∣ b then (p.totient : ℝ)⁻¹ else 0

noncomputable def extraKernel (b n : ℕ) : ArithmeticFunction ℝ :=
  primeWeight (extraWeight b n)

theorem extraKernel_nonneg (b n r : ℕ) : 0 ≤ extraKernel b n r := by
  change 0 ≤ if r=0 then 0 else (r.primeFactorsList.map (extraWeight b n)).prod
  split
  · norm_num
  · apply List.prod_nonneg
    intro x hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    unfold extraWeight
    split <;> positivity

theorem extraKernel_prime_power (b n : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    extraKernel b n (p^k) = (if p ∣ n ∧ ¬p ∣ b then ((p-1 : ℕ) : ℝ)⁻¹ else 0)^k := by
  rw [extraKernel, primeWeight_pow _ hp, extraWeight, Nat.totient_prime hp]

/-- Removing additional Euler factors from the coprimality-restricted coefficient is
Dirichlet convolution with the nonnegative geometric weight on those primes. -/
theorem coefficient_convolution {b n : ℕ} (hb : b ∣ n) :
    coefficient n = coefficient b * extraKernel b n := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ (coefficient_mult n) _
    ((coefficient_mult b).mul (primeWeight_mult _))).2
  intro p k hp
  cases k with
  | zero => simp [(coefficient_mult n).1, (coefficient_mult b).1, (primeWeight_mult (extraWeight b n)).1]
  | succ k =>
    rw [coefficient_convolve_power b _ hp]
    rw [primeWeight_pow _ hp, primeWeight_pow _ hp,
      coefficient_prime b hp]
    cases k with
    | zero =>
      rw [pow_one, coefficient_prime n hp]
      have hbn : p ∣ b → p ∣ n := fun h => h.trans hb
      by_cases hpb : p ∣ b <;> by_cases hpn : p ∣ n <;> simp_all [extraWeight]
    | succ j =>
      rw [coefficient_higher_power n hp j]
      by_cases hpb : p ∣ b <;> by_cases hpn : p ∣ n <;>
        simp [extraWeight, hpb,hpn,pow_succ]
      ring

end OMA.GoldbachMainTerm
