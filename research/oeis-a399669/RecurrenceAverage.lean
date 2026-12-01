import RecurrenceMean
import RecurrencePairs

namespace A399669
open Filter Topology Real Finset

/-- Removing the first occurrence with partner 3 costs at most one pair for
each possible first prime. -/
theorem recurrentPairs_count_bounds (X : ℕ) :
    (recurrentPairs X).card ≤ previousMass 0 1 0 0 X ∧
    previousMass 0 1 0 0 X ≤ (recurrentPairs X).card + (2*X+2).primeCounting := by
  rw [previousMass_eq_pairs]
  refine ⟨card_le_card (filter_subset ..),?_⟩
  let E := (Nat.primesLE (2*X+2)).product ({3} : Finset ℕ)
  have hs : countedPairs 0 1 0 0 X ⊆ recurrentPairs X ∪ E := by
    rintro ⟨p,q⟩ hpq
    by_cases hq : 3<q
    · exact mem_union_left _ (mem_filter.2 ⟨hpq,hq⟩)
    obtain ⟨h,h2,_,_⟩ := mem_filter.1 hpq
    have hp := (mem_product.1 (mem_filter.1 h).1).1
    change 2<q at h2
    have eq : q=3 := by omega
    exact mem_union_right _ (mem_product.2 ⟨hp,mem_singleton.2 eq⟩)
  simpa [E,Nat.primesLE_card_eq_primeCounting] using (card_le_card hs).trans (card_union_le (recurrentPairs X) E)

/-- Recurrent ordered prime pairs have the same leading count as all ordered
pairs, since the single first occurrence per prime has zero normalized mass. -/
theorem recurrentPairs_asymptotic :
    Tendsto (fun X : ℕ => ((recurrentPairs X).card:ℝ)*(log X/X)^2) atTop (𝓝 2) := by
  have ht := previousMass_asymptotic 0 1 0 0 (by decide)
  rw [meanCoefficient_one] at ht
  have hl := ht.sub (omitted_pair_budget_negligible 0 1 0)
  rw [sub_zero] at hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl ht
  · filter_upwards with X
    have hle : (2*X+2).primeCounting ≤ omittedPairBudget 0 1 0 (2*X+2) := by
      unfold omittedPairBudget
      nlinarith
    have hh := (recurrentPairs_count_bounds X).2.trans (Nat.add_le_add_left hle _)
    have hreal : (previousMass 0 1 0 0 X:ℝ)-(omittedPairBudget 0 1 0 (2*X+2):ℝ) ≤ (recurrentPairs X).card := by
      have : (previousMass 0 1 0 0 X:ℝ) ≤ (recurrentPairs X).card+(omittedPairBudget 0 1 0 (2*X+2):ℝ) := by exact_mod_cast hh
      linarith
    simpa only [sub_mul] using mul_le_mul_of_nonneg_right hreal (sq_nonneg (log X/X))
  · exact Eventually.of_forall fun X => mul_le_mul_of_nonneg_right (Nat.cast_le.2 (recurrentPairs_count_bounds X).1) (sq_nonneg _)

theorem recurrentPairs_eventually_positive : ∀ᶠ X : ℕ in atTop, 0<(recurrentPairs X).card := by
  filter_upwards [recurrentPairs_asymptotic.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<2))] with X h
  by_contra! hz
  have he : (recurrentPairs X).card=0 := by omega
  simp [he] at h

/-- The sum of the index distances since the preceding occurrence, over all
recurrent ordered summands up to index X, is asymptotic to X²/log X. -/
theorem recurrenceMass_asymptotic :
    Tendsto (fun X : ℕ => (recurrenceMass X:ℝ)*log X/X^2) atTop (𝓝 1) := by
  have ht := primeSpan_pooled_asymptotic.div_const 2
  norm_num at ht
  apply ht.congr
  intro X
  have hs := congrArg (Nat.cast (R:=ℝ)) (twice_recurrenceMass X)
  push_cast at hs
  change (∑p∈(2*X+2).primesLE with 2<p,(primeSpan (2*X+2-p):ℝ))*log X/X^2/2=_
  rw [←hs]
  ring

/-- The arithmetic mean recurrence time among the returning ordered prime
summands is asymptotic to one half of log X, measured in index steps. -/
theorem recurrence_average_asymptotic :
    Tendsto (fun X : ℕ => ((recurrenceMass X:ℝ)/(recurrentPairs X).card)/log X) atTop (𝓝 (1/2)) := by
  have ht := recurrenceMass_asymptotic.div recurrentPairs_asymptotic (by norm_num)
  apply ht.congr'
  filter_upwards [recurrentPairs_eventually_positive,eventually_gt_atTop (1:ℕ)] with X hp hx
  have hx' : 1<(X:ℝ) := by exact_mod_cast hx
  have hcn : ((recurrentPairs X).card:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hX : (X:ℝ) ≠ 0 := by linarith
  change ((recurrenceMass X:ℝ)*log X/X^2)/(((recurrentPairs X).card:ℝ)*(log X/X)^2)=_
  field_simp [hcn,hX,(log_pos hx').ne']

end A399669
#print axioms A399669.recurrentPairs_asymptotic
#print axioms A399669.recurrentPairs_eventually_positive
#print axioms A399669.recurrenceMass_asymptotic
#print axioms A399669.recurrence_average_asymptotic
