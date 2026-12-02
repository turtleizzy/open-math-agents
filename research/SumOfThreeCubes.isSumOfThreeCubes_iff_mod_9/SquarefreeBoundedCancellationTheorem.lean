import SquarefreeBoundedCancellation
import SquarefreeMertensReference

/-! Unconditional exponent-124 equivalence, using the original externally developed and kernel-checked Mertens theorem. -/
namespace ThreeCubesResearch.SquarefreeCubicApplication
open SquarefreeMertensBlocks SumOfThreeCubes

theorem bounded_census_42 : BoundedCensus 42 := bounded_census_from_mertens classical_mertens

theorem height_124_equivalence :
    (∀n:ℤ, IsSumOfThreeCubes n ↔ ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) ↔ CancellationWindow 124 :=
  window_from_mertens classical_mertens

#print axioms bounded_census_42
#print axioms height_124_equivalence
end ThreeCubesResearch.SquarefreeCubicApplication
