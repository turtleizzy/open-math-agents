import EnergyPrime
import EnergySieveData

namespace A399669.Energy

/-- The four linear prime constraints have sieve dimension four. -/
theorem four_le_prime_term (N P p : ℕ) (hs : Squarefree P) (hp : p.Prime) :
    4/(p:ℝ) ≤ (sieve N P hs).selbergTerms p := by
  rw [BoundingSieve.selbergTerms_apply,hp.primeFactors,Finset.prod_singleton]
  change 4/(p:ℝ) ≤ rho p*(1-rho p)⁻¹
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ)<p := by linarith
  have hsub : 6*p≤4*p^2 := by nlinarith only [hp.two_le,Nat.mul_le_mul_right p hp.two_le]
  have hnu : rho p=(4*(p:ℝ)^2-6*p+3)/(p:ℝ)^3 := by
    change (zeroCount p:ℝ)/(p:ℝ)^3=_
    rw [zeroCount_prime hp]
    push_cast [Nat.cast_sub hsub]
    rfl
  have hden : 0<1-rho p := by
    rw [hnu]
    apply sub_pos.2
    rw [div_lt_one (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.2 hp2) (sq_nonneg ((p:ℝ)-1)),sq_nonneg ((p:ℝ)-2),hp2]
  rw [←div_eq_mul_inv,div_le_div_iff₀ hp0 hden,hnu]
  field_simp
  nlinarith only [sq_nonneg ((p:ℝ)-2),hp2,mul_nonneg (sub_nonneg.2 hp2) (sq_nonneg (p:ℝ))]

end A399669.Energy
#print axioms A399669.Energy.four_le_prime_term
