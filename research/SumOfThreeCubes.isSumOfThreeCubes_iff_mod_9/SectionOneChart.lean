import SectionProjectiveCharts

/-! A single affine polynomial Bézout identity and one nonzero leading
coefficient suffice for a uniform projective integer certificate. -/
namespace ThreeCubesResearch.SectionOneChart
open Polynomial SectionProjectiveCharts

theorem leading_remainder (p : ℤ[X]) (d : ℕ) (a b : ℤ) :
    b∣value p d a b-p.coeff d*a^d := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨v,hv⟩ := hp
    obtain ⟨w,hw⟩ := hq
    refine ⟨v+w,?_⟩
    simp only [value,homogenize_add,map_add,coeff_add] at hv hw ⊢
    linear_combination hv+hw
  | monomial j c =>
    by_cases hj : j≤d
    · have val : value (monomial j c) d a b=c*a^j*b^(d-j) := by
        rw [value,←C_mul_X_pow_eq_monomial,homogenize_C_mul,homogenize_X_pow hj]
        simp
        ring
      rw [val,coeff_monomial]
      by_cases eq : j=d
      · simp [eq]
      · simp [eq]
        obtain ⟨k,hk⟩ : ∃ k, d-j=k+1 := ⟨d-j-1,by omega⟩
        exact ⟨c*a^j*b^k,by rw [hk]; ring⟩
    · simp [value,homogenize_monomial_of_lt (Nat.lt_of_not_ge hj),coeff_monomial,
        show j≠d by omega]

theorem single_chart (A U : Fin 3 → ℤ[X]) (d k : ℕ) (c : ℤ) (j : Fin 3)
    (da : ∀ i,(A i).natDegree≤d) (du : ∀ i,(U i).natDegree≤k)
    (eq : ∑ i,U i*A i=C c) (a b : ℤ) (cop : IsCoprime a b) :
    ∃ W : Fin 3 → ℤ, ∑ i,W i*value (A i) d a b=(c*(A j).coeff d^(k+d))*c := by
  let K := k+d
  let m := (A j).coeff d
  let P := fun i => value (A i) d a b
  let V := fun i => value (U i) k a b
  have hv : ∑ i,V i*P i=c*b^K := chart_certificate U A k d c du da eq a b
  obtain ⟨w,ew⟩ := leading_remainder (A j) d a b
  have e : P j=m*a^d+b*w := by dsimp [P,m]; linarith
  obtain ⟨z,ez⟩ := sub_dvd_pow_sub_pow (m*a^d) (-(b*w)) K
  have base : m*a^d- -(b*w)=P j := by linarith
  rw [base] at ez
  let W := fun i => ((-w)^K)*V i + if i=j then c*z else 0
  have h₁ : ∑ i,W i*P i=(c*m^K)*a^(d*K) := by
    simp only [W,add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum,hv,
      ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [show -(b*w)=b*(-w) by ring,mul_pow,mul_pow] at ez
    rw [pow_mul]
    linear_combination -c*ez
  exact RescaledSectionTargets.combine_charts cop P W V h₁ hv

#print axioms leading_remainder
#print axioms single_chart
end ThreeCubesResearch.SectionOneChart
