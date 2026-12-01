import ShiftedPrimeSieve
import APAsymptotic

namespace A399669
open Filter Topology

theorem primeClassAsymptotic : PrimeClassAsymptotic := by
  intro d h hd hc
  have he (X : ℕ) : (Nat.primesLE X).filter (fun q => q ≡ h [MOD d]) =
      primes_through d h 0 X := by
    ext q
    simp only [primes_through,Finset.mem_filter,Nat.mem_primesLE,Finset.mem_range,Nat.lt_succ_iff]
    exact ⟨fun hh => ⟨hh.1.1,hh.1.2,hh.2,hh.1.2.pos⟩,fun hh => ⟨⟨hh.1,hh.2.1⟩,hh.2.2.1⟩⟩
  simpa only [he] using primes_through_asymptotic d h 0 hd hc

/-- The partner's prime predecessors at any of the previous L even numbers. -/
def badPartners (L X : ℕ) :=
  (Finset.Icc 1 L).biUnion (fun j => shiftedPrimePairs (2*j) X)

theorem badPartners_negligible (L : ℕ) :
    Tendsto (fun X : ℕ => ((badPartners L X).card:ℝ)*(Real.log X/X)) atTop (𝓝 0) := by
  classical
  have h (j : ℕ) (hj : j∈Finset.Icc 1 L) :
      Tendsto (fun X : ℕ => ((shiftedPrimePairs (2*j) X).card:ℝ)*(Real.log X/X)) atTop (𝓝 0) := by
    simpa only [←mul_div_assoc] using shiftedPrimePairs_density_zero primeClassAsymptotic
      (show 0<2*j by have := (Finset.mem_Icc.1 hj).1;omega)
  have hsum := tendsto_finsetSum (Finset.Icc 1 L) h
  simp only [Finset.sum_const_zero] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hsum
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with X hX
    have hl : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hX)
    positivity
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with X hX
    have hl : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hX)
    rw [←Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.card_biUnion_le

end A399669
#print axioms A399669.primeClassAsymptotic
#print axioms A399669.badPartners_negligible
