import Dec29DyadicCountMain
import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! The remaining uniformity problem is equivalent to the exact type in Formal Conjectures. -/
namespace ThreeCubesResearch.DyadicCount

open Stride
open SumOfThreeCubes

def FiniteTests (n : ℤ) :=
  ∀ m : ℕ, 0< m → ∃ T : ℕ → Vec, Row n T ∧ Uniform T ∧
    ∀ p : ℕ, p.Prime → Odd p → p∣m → Many T p

def Simultaneous (n : ℤ) :=
  ∃ T : ℕ → Vec, Row n T ∧ Uniform T ∧ ∀ p : ℕ, p.Prime → Odd p → Many T p

theorem simultaneous_iff (n : ℤ) : Simultaneous n ↔ IsSumOfThreeCubes n := by
  unfold Simultaneous
  rw [← all_primes n]
  constructor
  · rintro ⟨x,y,z,e⟩
    exact ⟨x,y,z,e.symm⟩
  · rintro ⟨x,y,z,e⟩
    exact ⟨x,y,z,e.symm⟩

theorem target_iff :
    (type_of% @SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9) ↔
    (∀ n : ℤ, FiniteTests n → Simultaneous n) := by
  constructor
  · exact fun h n g => (simultaneous_iff n).mpr ((h n).mpr ((finite_primes n).mpr g))
  · intro h n
    exact ⟨mod_9_of_isSumOfThreeCubes n,fun g =>
      (simultaneous_iff n).mp (h n ((finite_primes n).mp g))⟩

#print axioms simultaneous_iff
#print axioms target_iff

end ThreeCubesResearch.DyadicCount
