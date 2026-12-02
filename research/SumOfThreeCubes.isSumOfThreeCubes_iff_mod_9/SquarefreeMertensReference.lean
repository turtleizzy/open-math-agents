import SquarefreeEulerProduct
import PrimeNumberTheoremAnd.IEANTN.Mertens

/-! The prime-reciprocal estimate used for the sieve, from the pinned
PrimeNumberTheoremAnd project. Both endpoints below have no remaining analytic premises. -/
namespace ThreeCubesResearch.SquarefreeMertensBlocks
open Real Finset

theorem classical_mertens : MertensInput := by
  refine ⟨Mertens.M,log 4+6+Mertens.E₁,by positivity [Mertens.E₁.nonneg],?_⟩
  intro x hx
  dsimp only [harmonic,primesTo]
  rw [Mertens.sum_prime_div_eq]
  convert Mertens.E₂p.abs_le hx using 1 <;> ring_nf

theorem large_blocks : ∃K:ℕ, 633≤K ∧ ∀x:ℝ, (K:ℝ)≤x →
    ∀ (S : Finset ℕ), S⊆primesTo (x^2) \ primesTo x → ∀g:ℕ→ℝ,
    (∀p∈S,g p≤3/(p:ℝ)) → (∑p∈S,g p)≤21/10 := block_mass classical_mertens
theorem large_euler_products : ∃c:ℝ, 0<c ∧ ∀y:ℝ, 2≤y →
    ∀ (S : Finset ℕ), S⊆primesTo y → ∀g:ℕ→ℝ,
    (∀p∈S, 0≤g p ∧ g p≤1/2 ∧ g p≤3/(p:ℝ)) →
    c/(log y)^3 ≤ ∏p∈S,(1-g p) := euler_lower classical_mertens

#print axioms large_blocks
#print axioms large_euler_products
end ThreeCubesResearch.SquarefreeMertensBlocks
