import Dec30QCFluxBox

/-! The first rows are bounded integer measurements on a finite coefficient box. -/
namespace ThreeCubesResearch.QC

namespace Flux
open PowerSeries
open ICN.Thue (S ZS O ι ix coeff_O coeff_ι mem_O div_integral)
noncomputable section

local notation "δ" => PowerSeries.derivative ℚ


variable {l m a : ℚ} {r v w : S}

variable {P Q : Poly} {N x t y : ℚ} {j L : ℕ}

variable {T d h B : ℕ}

theorem val_bound (u : Region l m a N)
    (hp : ∀ i, |P.coeff i| ≤ (B:ℚ)) (i : ℕ) :
    |coeff i (val a P)| ≤ (N^2)^i * B := by
  rw [coeff_val,abs_mul,abs_pow]
  have ha := u.den.trans (show N≤N^2 by nlinarith [u.big])
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha _) (hp i) (abs_nonneg _)
    (by positivity)

theorem measurement (u : Region l m a N) (hb : Branch l m a r v w)
    (hp : ∀ i, |P.coeff i| ≤ (B:ℚ)) (hq : ∀ i, |Q.coeff i| ≤ (B:ℚ)) (j : ℕ) :
    |coeff j (val a Q*r-val a P)| ≤ ((j:ℚ)+2)*(N^2)^j*B := by
  have hmul : |coeff j (val a Q*r)| ≤ ((j:ℚ)+1)*((N^2)^j*B) := by
    rw [coeff_mul]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply le_trans (b:=∑ _i ∈ Finset.HasAntidiagonal.antidiagonal j, (N^2)^j*(B:ℚ))
    · refine Finset.sum_le_sum fun i hi => ?_
      rw [abs_mul]
      apply le_trans (mul_le_mul (val_bound u hq i.1) (hb.coeff u i.2)
        (abs_nonneg _) (by positivity))
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hi,pow_add]
      exact le_of_eq (by ring)
    simp [nsmul_eq_mul]
  rw [map_sub]
  apply (abs_sub _ _).trans
  exact (add_le_add hmul (val_bound u hp j)).trans (le_of_eq (by ring))

theorem measurement_bound (u : Region l m a (T:ℚ)) (hb : Branch l m a r v w)
    (hp : ∀ i, |P.coeff i| ≤ (B:ℚ)) (hq : ∀ i, |Q.coeff i| ≤ (B:ℚ))
    (hj : j < 2*d) :
    |coeff j (val a Q*r-val a P)| ≤ ((T^(6*d)*B:ℕ):ℚ) := by
  have hg : 24 ≤ T := by exact_mod_cast u.big
  have ht : 2*d+1 ≤ T^(2*d) := by
    exact Nat.succ_le_of_lt ((Nat.lt_two_pow_self (n:=2*d)).trans_le (Nat.pow_le_pow_left (by omega) _))
  have h : (j+2)*(T^2)^j*B ≤ T^(6*d)*B := by
    apply Nat.mul_le_mul_right
    apply le_trans (Nat.mul_le_mul (show j+2≤T^(2*d) by omega)
      (show (T^2)^j≤T^(4*d) by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (by omega)))
    rw [← pow_add,show 2*d+4*d=6*d by omega]
  apply (measurement u hb hp hq j).trans
  exact_mod_cast h

#print axioms measurement
#print axioms measurement_bound

end
end Flux

end ThreeCubesResearch.QC
