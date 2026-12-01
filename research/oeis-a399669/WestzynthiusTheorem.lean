import WestzynthiusGaps
import WestzynthiusIndex

namespace A399669.Westzynthius
open Filter Real

/-- Westzynthius's 1931 theorem in the prime-index normalization used in
the formal statement of the solved variant of Erdős problem 5. -/
theorem indexed_westzynthius :
    ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (fun i => (primeGap (n i):ℝ)/log (n i)) atTop atTop :=
  indexed_westzynthius_of_prior superlog_prime_gaps

end A399669.Westzynthius
#print axioms A399669.Westzynthius.indexed_westzynthius
