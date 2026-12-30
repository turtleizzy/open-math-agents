import Dec30QCFluxMass

/-! Derivative and evaluation estimates, including tails with a prescribed zero at the origin. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m a r x H J : ℚ} {P Q : Poly} {d i j L : ℕ}


theorem eval_tail (hr : 0 ≤ r) {t : ℚ} (ht : 0 ≤ t) (ht' : t≤1)
    (hx : |x| ≤ r*t) (hd : X^L ∣ P) :
    |P.eval x| ≤ mass r P*t^L := by
  rw [eval_eq_sum,Polynomial.sum,mass,Finset.sum_mul]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine Finset.sum_le_sum fun i hi => ?_
  have hl : L ≤ i := le_of_not_gt fun h => mem_support_iff.mp hi (X_pow_dvd_iff.mp hd i h)
  rw [abs_mul,abs_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h := pow_le_pow_left₀ (abs_nonneg x) hx i
  rw [mul_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one ht ht' hl) (pow_nonneg hr _))

theorem eval_mass (hr : 0 ≤ r) (hx : |x| ≤ r) (P : Poly) : |P.eval x| ≤ mass r P := by
  simpa using eval_tail (P:=P) (L:=0) hr (t:=1) zero_le_one le_rfl
    (by simpa using hx) (by simp)

theorem mass_scaled (hr : 0 ≤ r) (ha : |a| * r ≤ 1) (P : Poly) :
    mass r (scaled a P) ≤ mass 1 P := by
  have ec (i : ℕ) : (scaled a P).coeff i=a^i*P.coeff i := by
    rw [← Polynomial.coeff_coe]
    exact coeff_val a P i
  have hs : (scaled a P).support ⊆ P.support := by
    intro i hi
    rw [mem_support_iff,ec] at hi
    exact mem_support_iff.mpr (right_ne_zero_of_mul hi)
  rw [mass_superset r hs]
  unfold mass
  refine Finset.sum_le_sum fun i _ => ?_
  rw [ec,abs_mul,abs_pow,mul_comm (|a| ^ i),mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (abs_nonneg a) hr) ha i) (abs_nonneg _)

theorem mass_deriv (hd : P.natDegree ≤ d) :
    mass 1 (derivative P) ≤ (d:ℚ)*mass 1 P := by
  conv_lhs => rw [decomp P,map_sum]
  apply le_trans (mass_sum zero_le_one _ _)
  rw [mass,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have e : derivative (C (P.coeff i)*X^i) = C (P.coeff i*(i:ℚ))*X^(i-1) := by
    rw [derivative_mul,derivative_C,zero_mul,zero_add,derivative_pow,derivative_X,
      map_mul,map_natCast]
    ring
  rw [e,mass_monomial,abs_mul,abs_of_nonneg (show 0 ≤ (i:ℚ) by positivity),one_pow,one_pow,
    mul_one,mul_one,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (le_natDegree_of_mem_supp i hi).trans hd) (abs_nonneg _)

theorem coeff_bound (P : Poly) (i : ℕ) : |P.coeff i| ≤ mass 1 P := by
  simpa using coeff_mass zero_le_one P i

theorem mass_box (hd : P.natDegree ≤ d) (hp : ∀ i, |P.coeff i| ≤ H) :
    mass 1 P ≤ ((d:ℚ)+1)*H := by
  rw [mass_range 1 (show P.natDegree < d+1 by omega)]
  apply le_trans (b:=∑ _i ∈ Finset.range (d+1), H)
  · exact Finset.sum_le_sum fun i _ => by simpa using hp i
  simp [nsmul_eq_mul]

theorem mass_const_mul (P : Poly) (j : ℕ) : mass 1 (j*P)=j*mass 1 P := by
  simpa using mass_C_mul 1 j P

theorem power_sup (hr : 0 ≤ r) (hp : mass r P ≤ H) (d : ℕ) :
    mass r (P^d) ≤ H^d :=
  (mass_pow hr P d).trans (pow_le_pow_left₀ (mass_nonneg hr P) hp _)

theorem prod_sup (hr : 0 ≤ r) (hp : mass r P ≤ H) (hq : mass r Q ≤ J) :
    mass r (P*Q) ≤ H*J :=
  (mass_mul hr P Q).trans (mul_le_mul hp hq (mass_nonneg hr Q)
    ((mass_nonneg hr P).trans hp))

#print axioms eval_tail
#print axioms mass_scaled
#print axioms mass_deriv

end
end Flux

end ThreeCubesResearch.QC
