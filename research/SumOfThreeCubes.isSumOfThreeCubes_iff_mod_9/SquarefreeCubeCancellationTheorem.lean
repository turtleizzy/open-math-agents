import SquarefreeCubicSieve
import SquarefreeMinimalObstructions

/-! # Squarefree denominators and cancellation at a single largest prime

These statements combine the elementary sieve with the tangent-pencil construction.
The equivalences isolate the remaining integral descent on the original surface.
-/

namespace ThreeCubesResearch.SquarefreeCubeCancellationTheorem

open SumOfThreeCubes SquarefreeCubicApplication

theorem squarefree_values : SieveInput := SquarefreeCubicSieve.exists_pair

/-- All three fractions may be taken individually in lowest terms, with the same positive
squarefree denominator. Its prime factors are large and avoid the prescribed target. -/
theorem squarefree_denominator (n : ℤ) (hn : ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) (L : ℕ) :
    ∃ (D : ℕ) (a : Fin 3 → ℤ), 0 < D ∧ Squarefree D ∧
      (∀ p : ℕ, p.Prime → p ∣ D → L < p ∧ ¬(p : ℤ) ∣ n) ∧
      a 0 ^ 3 + a 1 ^ 3 + a 2 ^ 3 = n * (D : ℤ) ^ 3 ∧ ∀ i, IsCoprime (D : ℤ) (a i) :=
  exists_reduced squarefree_values n hn L

theorem largest_prime_equivalence :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
      ∃ B : ℕ, ∀ (p : ℕ) (m : ℤ), p.Prime → B < p →
        (∀ l : ℕ, l.Prime → (l : ℤ) ∣ m → l < p) →
        IsSumOfThreeCubes ((p : ℤ) ^ 3 * m) → IsSumOfThreeCubes m :=
  largest_prime_iff squarefree_values

/-- The project statement itself, with the single remaining cancellation hypothesis. -/
theorem project_target_of_largest_prime (cancel : LargestPrimeCancellation) :
    type_of% @SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9 :=
  largest_prime_equivalence.mpr cancel

theorem fixed_target_equivalence (n : ℤ) (hn : Admissible n) :
    IsSumOfThreeCubes n ↔ ∃ B, LargestStepAt n B :=
  fixed_target_iff squarefree_values hn

theorem disjoint_minimal_obstructions {n : ℤ} (hn : Admissible n)
    (failure : ¬IsSumOfThreeCubes n) (L : ℕ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, Obstruction n L (f i)) ∧
      Pairwise (fun i j => (f i).Coprime (f j)) :=
  disjoint_obstructions squarefree_values hn failure L

#print axioms squarefree_values
#print axioms squarefree_denominator
#print axioms largest_prime_equivalence
#print axioms project_target_of_largest_prime
#print axioms fixed_target_equivalence
#print axioms disjoint_minimal_obstructions

end ThreeCubesResearch.SquarefreeCubeCancellationTheorem
