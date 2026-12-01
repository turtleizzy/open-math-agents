import LogarithmicCounts
import WeakPNT

namespace A399669
open Filter Topology
open scoped Classical

/-- At least d X/log X indices in each fixed progression have more than
c X/(log X)^2 prime summands in the next even partition that occur in none
of the previous L even partitions. L is an arbitrary fixed natural number. -/
theorem many_new_after_gap (L m a : ℕ) (hm : 0 < m) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ᶠ X : ℕ in atTop,
      d*((X:ℝ)/Real.log X) ≤ (richAbove L m a X (c*X/(Real.log X)^2)).card :=
  many_logarithmic_of_prime_counts (by simpa only [PrimeProgressionLower,mul_div_assoc] using
    primes_through_progression_lower) L m a hm

/-- The case of one preceding even number with every condition written as in A399669. -/
theorem many_new_summands_source_statement (m a : ℕ) (hm : 0 < m) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ᶠ X : ℕ in atTop,
      d*((X:ℝ)/Real.log X) ≤ (((Finset.range (X+1)).filter fun n =>
        1<n ∧ n ≡ a [MOD m] ∧ c*X/(Real.log X)^2 <
          (((Finset.range (2*n)).filter fun p => p.Prime ∧ ¬(2*n-p).Prime ∧ (2*n+2-p).Prime).card:ℝ)).card:ℝ) := by
  simpa only [richAbove,newAcross_one,counts] using many_new_after_gap 1 m a hm

end A399669
#print axioms A399669.many_new_after_gap
#print axioms A399669.many_new_summands_source_statement
