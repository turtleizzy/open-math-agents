import EnergyGrowth
import EnergyLocalFactor
import EnergySelbergDenominator

namespace A399669.Energy
open Filter Topology

theorem dimensionFour : DimensionFour := by
  obtain ⟨c,hc,h⟩ := A399669.EnergySelberg.denominator_lower
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ)] with Y hY N
  exact h Y hY _ rfl (fun p hp => four_le_prime_term N _ p (squarefree_primorial Y) (Nat.mem_primesLE.1 hp).2)

/-- The number of ordered prime triples with prime fourth form in a box is
O(N³/log⁴ N). The implied constant is independent of the box. -/
theorem prime_triples_upper :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop,
      ((primeTriples N).card:ℝ) ≤ C*(N:ℝ)^3/(Real.log N)^4 :=
  triples_bound_of_denominator dimensionFour

/-- The upper bound is uniform in the number of preceding partitions. -/
theorem second_moment_upper :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ L : ℕ,
      (secondMoment L X:ℝ) ≤ C*(X:ℝ)^3/(Real.log X)^4 :=
  secondMoment_bound_of_denominator dimensionFour

end A399669.Energy
#print axioms A399669.Energy.dimensionFour
#print axioms A399669.Energy.prime_triples_upper
#print axioms A399669.Energy.second_moment_upper
