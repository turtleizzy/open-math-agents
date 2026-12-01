import OMAStatements.S_oeis_a399669
import ManyIndices
import NearLinearTheorem

namespace A399669
open Filter

/-- Equality with the catalogue's predicate, keeping the strict upper bound on the prime. -/
theorem mem_counts_iff (n p : ℕ) : p ∈ counts n ↔
    p.Prime ∧ p < 2*n ∧ ¬(2*n-p).Prime ∧ (2*n+2-p).Prime := by
  simp only [counts, Finset.mem_filter, Finset.mem_range]
  tauto

/-- The unproved catalogue problem is precisely universal positivity of the counts. -/
theorem catalogue_iff_all_positive : (type_of% @OMA.S_oeis_a399669.main) ↔
    ∀ n : ℕ, 105 < n → 0 < (counts n).card := by
  constructor
  · intro h n hn
    obtain ⟨p,hp⟩ := h n hn
    exact Finset.card_pos.mpr ⟨p,(mem_counts_iff n p).mpr hp⟩
  · intro h n hn
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (h n hn)
    exact ⟨p,(mem_counts_iff n p).mp hp⟩

/-- The unconditional result with the natural counting predicates spelled out. -/
theorem many_near_linear_source_statement (s m a : ℕ) (hm : 0 < m) :
    ∀ᶠ X : ℕ in atTop, X^s <
      ((Finset.range (X+1)).filter fun n =>
        n % m = a % m ∧ n^s <
          ((Finset.range (2*n)).filter fun p =>
            p.Prime ∧ ¬(2*n-p).Prime ∧ (2*n+2-p).Prime).card^(s+1)).card^(s+1) :=
  many_near_linear_every_class s m a hm

end A399669

#print axioms A399669.mem_counts_iff
#print axioms A399669.catalogue_iff_all_positive
#print axioms A399669.many_near_linear_source_statement
