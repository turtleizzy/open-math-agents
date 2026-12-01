import PairClasses
import PairTriangle

namespace A399669
open Filter Topology

/-- The exact mean coefficient for indices congruent to a modulo m. -/
noncomputable def meanCoefficient (m a : ℕ) : ℝ :=
  (pairResidues m a).card * (2 * ((2*m).totient:ℝ)⁻¹^2)

theorem meanCoefficient_pos (m a : ℕ) (hm : 0 < m) : 0 < meanCoefficient m a := by
  have hc := Finset.card_pos.2 (pairResidues_nonempty m a hm)
  have ht := Nat.totient_pos.2 (show 0 < 2*m by omega)
  unfold meanCoefficient
  positivity

private lemma reduced_mean (m a : ℕ) (hm : 0 < m) :
    Tendsto (fun X : ℕ => ((reducedPairs m a X).card:ℝ)*(Real.log X/X)^2)
      atTop (𝓝 (meanCoefficient m a)) := by
  have hcell (r : ℕ×ℕ) (hr : r∈pairResidues m a) := by
    obtain ⟨_,hu,hv,_⟩ := Finset.mem_filter.1 hr
    exact pairTriangle_asymptotic (2*m) r.1 r.2 (by omega) hu hv
  have hs := tendsto_finsetSum (pairResidues m a) hcell
  simpa only [reducedPairs_by_residue m a _ hm,Nat.cast_sum,Finset.sum_mul,
    Finset.sum_const,nsmul_eq_mul,meanCoefficient] using hs

/-- For every fixed history length L the new-summand count in a fixed index
progression has the same positive mean constant, including L = 0. -/
theorem previousMass_asymptotic (L m a B : ℕ) (hm : 0 < m) :
    Tendsto (fun X : ℕ => (previousMass L m a B X:ℝ)*(Real.log X/X)^2)
      atTop (𝓝 (meanCoefficient m a)) := by
  have hr := reduced_mean m a hm
  have he := omitted_pair_budget_negligible L m B
  have hl := hr.sub he
  have hu := hr.add he
  rw [sub_zero] at hl
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
  · intro X
    have h := (abs_le.1 (mass_difference_bound L m a B X hm)).1
    have hw := mul_le_mul_of_nonneg_right h (sq_nonneg (Real.log X/X))
    dsimp at *
    linarith only [hw]
  · intro X
    have h := (abs_le.1 (mass_difference_bound L m a B X hm)).2
    have hw := mul_le_mul_of_nonneg_right h (sq_nonneg (Real.log X/X))
    dsimp at *
    linarith only [hw]

theorem meanCoefficient_one (a : ℕ) : meanCoefficient 1 a = 2 := by
  norm_num [meanCoefficient,pairResidues_one,Nat.totient_two]

/-- For OEIS A399669 itself, the cumulative count through X is asymptotic
to 2X²/(log X)². The prime predicates and strict upper endpoint are explicit. -/
theorem source_count_mean :
    Tendsto (fun X : ℕ =>
      ((∑ n∈((Finset.range (X+1)).filter fun n => 0<n),
        ((Finset.range (2*n)).filter fun p => p.Prime ∧
          ¬(2*n-p).Prime ∧ (2*n+2-p).Prime).card:ℕ):ℝ) * (Real.log X/X)^2)
      atTop (𝓝 2) := by
  simpa only [previousMass,newAcross_one,counts,meanCoefficient_one,Nat.modEq_one,and_true]
    using previousMass_asymptotic 1 1 0 0 (by decide)

end A399669
#print axioms A399669.meanCoefficient_pos
#print axioms A399669.previousMass_asymptotic
#print axioms A399669.source_count_mean
