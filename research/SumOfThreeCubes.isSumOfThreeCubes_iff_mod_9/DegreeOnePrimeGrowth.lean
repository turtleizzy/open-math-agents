import DegreeOnePrimeNorm

/-! Summing the finite Euler factors shows logarithmic growth at dyadic exponents.
A factor of two is sufficient for obtaining positive mass on infinitely many intervals. -/
noncomputable section
namespace ThreeCubesResearch.DegreeOnePrimeEuler
open Finset NumberField
variable (K : Type*) [Field K] [NumberField K]

theorem positive_mass :
    ∃ c : ℝ, 0<c ∧ ∃ b : ℕ, ∃ D : ℝ, ∀ j : ℕ, 0<j →
      Real.log (c*j) ≤
        2*(∑ p ∈ Nat.primesBelow (8^(j+b)+1), (degreeCount K p:ℝ)/p)+D := by
  classical
  obtain ⟨c,hc,b,growth⟩ := harmonic_growth K
  let D := (Module.finrank ℤ (𝓞 K):ℝ) * ∑' n:ℕ, (1:ℝ)/(n:ℝ)^2
  refine ⟨c,hc,b,2*D,?_⟩
  intro j hj
  let Y := 8^(j+b)
  have prod : (∏ P ∈ primes K Y, (1-normInv K P)⁻¹) ≤
      Real.exp (2*(∑ P ∈ primes K Y, normInv K P)) := by
    rw [mul_sum,Real.exp_sum]
    apply prod_le_prod
    · intro P hP
      have hp := norm_ge_two K (mem_filter.mp hP).2
      have p : (1:ℝ)<P.absNorm := by exact_mod_cast (show 1<P.absNorm from hp)
      exact inv_nonneg.mpr (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ p).le)
    · intro P hP
      have h2 := norm_ge_two K (mem_filter.mp hP).2
      have x := normInv K P
      have hn : 0≤normInv K P := by unfold normInv; positivity
      have hhalf : normInv K P≤(2:ℝ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast h2)
      norm_num at hhalf
      have hden : 0<1-normInv K P := by linarith
      apply le_trans _ (Real.add_one_le_exp _)
      rw [inv_le_iff_one_le_mul₀ hden]
      nlinarith [mul_nonneg hn (sub_nonneg.mpr hhalf)]
  have le := (growth j).trans ((finite_euler K Y).trans prod)
  have lc := Real.log_le_log (mul_pos hc (Nat.cast_pos.mpr hj)) le
  rw [Real.log_exp] at lc
  have bound := ideal_primes_bound K Y
  change _ ≤ (∑ p ∈ Nat.primesBelow (Y+1), (degreeCount K p:ℝ)/p) + D at bound
  change Real.log (c*j) ≤ 2*(∑ p ∈ Nat.primesBelow (Y+1), (degreeCount K p:ℝ)/p)+2*D
  linarith

#print axioms positive_mass
end ThreeCubesResearch.DegreeOnePrimeEuler
