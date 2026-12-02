import SplitPrimeSpectral
import SplitPrimePairZero
import SplitPrimeFourierCounts
import SmoothPrimeCancellationSeven
import SmoothPrimeCancellationThirteen

/-! Unconditional local proportion for the split-prime cancellation step in
the general reduction. The parameter k=0 corresponds to modulus p^4. -/
namespace ThreeCubesResearch.SharpSplitPrimeCancellation
open CancellationCounts SmoothPrimeCancellation

private theorem small_prime {p : ℕ} (prime : p.Prime) (hs : p%3=1) (hp : p<19) :
    p=7 ∨ p=13 := by
  interval_cases p <;> norm_num at *

theorem finite {p : ℕ} [Fact p.Prime] (hs : p%3=1) (n : ℤ) :
    primitiveRows p 0 ≤ 2*primitiveRows p n := by
  by_cases hp : 19≤p
  · obtain ⟨d,bd,h⟩ := SplitPrimeSpectral.spectrum hs (SplitPrimePairZero.pair_zero hs)
    exact SplitPrimeFourierCounts.finite_bound hp d bd h n
  · rcases small_prime Fact.out hs (by omega) with e|e
    · subst p; exact seven_bound n
    · subst p; exact thirteen_bound n

theorem one_third {p : ℕ} [Fact p.Prime] (hs : p%3=1) (k : ℕ) (n : ℤ) :
    count (p^3*p^(k+1)) ((p:ℤ)^3*n) ≤
      3*rowCount (0:V p) (p^2*p^(k+1)) ((p:ℤ)^3*n) :=
  SmoothPrimeCancellation.one_third (by omega) k n (finite hs n)

#print axioms finite
#print axioms one_third
end ThreeCubesResearch.SharpSplitPrimeCancellation
