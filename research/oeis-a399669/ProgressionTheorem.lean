import APGrowth
import EveryClassCounts

namespace A399669

/-- Every arithmetic progression contains arbitrarily large indices whose number of
counted primes exceeds the fourth root of the index. -/
theorem fourth_power_every_class (m a B : ℕ) (hm : 0 < m) :
    ∃ n > B, n ≡ a [MOD m] ∧ n < (counts n).card ^ 4 :=
  fourth_power_every_class_of_prime_growth prime_growth m a B hm

/-- The number of new prime summands is unbounded arbitrarily far out in every
arithmetic progression of indices. -/
theorem unbounded_every_class (m a B K : ℕ) (hm : 0 < m) :
    ∃ n > B, n ≡ a [MOD m] ∧ K < (counts n).card :=
  unbounded_every_class_of_prime_growth prime_growth m a B K hm

end A399669

#print axioms A399669.fourth_power_every_class
#print axioms A399669.unbounded_every_class
