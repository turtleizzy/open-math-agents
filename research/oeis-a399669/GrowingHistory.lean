import MeanNewSummands

namespace A399669
open Filter Real Topology

/-- Uniform mean upper bound for the union of the first H even prime shifts. -/
def AverageShiftBound : Prop := ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, ∀ H : ℕ,
  ((badPartners H N).card:ℝ) ≤ K*H*N/(log N)^2

theorem primes_eventual_cap : ∀ᶠ N : ℕ in atTop,
    (N.primeCounting:ℝ) ≤ 2*(N:ℝ)/log N := by
  have ht := primeClassAsymptotic 1 0 (by decide) (by decide)
  simp only [Nat.modEq_one,Finset.filter_true,Nat.primesLE_card_eq_primeCounting,Nat.totient_one,
    Nat.cast_one,inv_one] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),eventually_ge_atTop (2:ℕ)] with N h hn
  have hn0 : 1 < (N:ℝ) := by exact_mod_cast (show 1<N by omega)
  change (N.primeCounting:ℝ)*log N/N<2 at h
  exact (le_div_iff₀ (log_pos hn0)).2 ((div_lt_iff₀ (by linarith : (0:ℝ)<N)).1 h).le

/-- The normalized cost of forbidding H preceding partitions is uniformly at
most a constant times H/log X, apart from a term tending to zero. -/
theorem growing_budget (hgap : AverageShiftBound) (m B : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ H : ℕ,
      ((omittedPairBudget H m B (2*X+2):ℝ))*(log X/X)^2 ≤
        (omittedPairBudget 0 m B (2*X+2):ℝ)*(log X/X)^2+C*H/log X := by
  obtain ⟨K,hK,hbad⟩ := hgap
  let N (X : ℕ) := 2*X+2
  have ht : Tendsto N atTop atTop := tendsto_atTop.2 fun k =>
    (eventually_ge_atTop k).mono fun X hx => by dsimp [N];omega
  refine ⟨32*K,by positivity,?_⟩
  filter_upwards [ht.eventually hbad,ht.eventually primes_eventual_cap,eventually_ge_atTop (2:ℕ)] with X hb hp hx H
  have hx1 : 1<(X:ℝ) := by exact_mod_cast (show 1<X by omega)
  have hx0 : 0<(X:ℝ) := by linarith
  have hl := log_pos hx1
  have hle : (N X:ℝ)≤4*X := by exact_mod_cast (show N X≤4*X by dsimp [N];omega)
  have hlog : log (X:ℝ)≤log (N X:ℝ) := log_le_log hx0
    (by exact_mod_cast (show X≤N X by dsimp [N];omega))
  have hbad' : ((badPartners H (N X)).card:ℝ) ≤ (K*H)*(4*X)/(log X)^2 := (hb H).trans (by gcongr)
  have hp' : ((N X).primeCounting:ℝ) ≤ 2*(4*X)/log X := hp.trans (by gcongr)
  have he : omittedPairBudget H m B (N X) =
      omittedPairBudget 0 m B (N X)+(badPartners H (N X)).card*(N X).primeCounting := by
    simp only [omittedPairBudget,badPartners,Finset.Icc_eq_empty_of_lt (by decide : 0<1),Finset.biUnion_empty,
      Finset.card_empty,add_zero]
    ring
  change (omittedPairBudget H m B (N X):ℝ)*_ ≤ (omittedPairBudget 0 m B (N X):ℝ)*_+_
  rw [he,Nat.cast_add,Nat.cast_mul,add_mul]
  apply add_le_add_right
  calc
    _ ≤ ((K*H)*(4*X)/(log X)^2)*(2*(4*X)/log X)*(log X/X)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul hbad' hp' (by positivity) (by positivity)
    _ = _ := by field_simp;ring

/-- The exact average in every fixed index class persists for any history
length H(X) with H(X)/log X tending to zero. -/
theorem growing_mean_of_shift_bound (hgap : AverageShiftBound) (m a B : ℕ) (hm : 0 < m)
    (H : ℕ → ℕ) (hH : Tendsto (fun X : ℕ => (H X:ℝ)/log X) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (previousMass (H X) m a B X:ℝ)*(log X/X)^2)
      atTop (𝓝 (meanCoefficient m a)) := by
  obtain ⟨C,hC,hbound⟩ := growing_budget hgap m B
  have hbase := previousMass_asymptotic 0 m a B hm
  have hz := omitted_pair_budget_negligible 0 m B
  have hsmall : Tendsto (fun X : ℕ => 2*((omittedPairBudget 0 m B (2*X+2):ℝ)*(log X/X)^2)+C*(H X:ℝ)/log X)
      atTop (𝓝 0) := by simpa only [mul_zero,add_zero,mul_div_assoc] using (hz.const_mul 2).add (hH.const_mul C)
  have hl := hbase.sub hsmall
  have hu := hbase.add hsmall
  rw [sub_zero] at hl
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  all_goals
    filter_upwards [hbound] with X hb
    have he1 := abs_le.1 (mass_difference_bound (H X) m a B X hm)
    have he0 := abs_le.1 (mass_difference_bound 0 m a B X hm)
    have h1 := mul_le_mul_of_nonneg_right he1.1 (sq_nonneg (log X/X))
    have h2 := mul_le_mul_of_nonneg_right he1.2 (sq_nonneg (log X/X))
    have h3 := mul_le_mul_of_nonneg_right he0.1 (sq_nonneg (log X/X))
    have h4 := mul_le_mul_of_nonneg_right he0.2 (sq_nonneg (log X/X))
    have h5 := hb (H X)
    linarith only [h1,h2,h3,h4,h5]

end A399669
#print axioms A399669.growing_budget
#print axioms A399669.growing_mean_of_shift_bound
