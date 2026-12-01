import TwoRepresentationsZero
import PrefixLower

namespace A336431
open OMA.S_oeis_a336431

/-- The exact multiplicity classification for every index through 20,000. -/
theorem prefix_classification {n : ℕ} (hn : 0 < n) (hu : n ≤ 20000) :
    0 < (heptagonalIndices n).ncard ∧ ((heptagonalIndices n).ncard = 1 ↔ n ∈ singletons) := by
  obtain ⟨hp,hl⟩ := prefix_lower hn hu
  refine ⟨hp,⟨?_,?_⟩⟩
  · intro h
    by_contra hbad
    have := hl hbad
    omega
  · intro h
    have := singleton_upper h
    omega

private lemma above_singletons {n : ℕ} (hn : 20000 < n) : n ∉ singletons := by
  have hbelow : singletonList.all (fun s => decide (s ≤ 5591)) = true := by decide
  intro h
  have := of_decide_eq_true (List.all_eq_true.mp hbelow n (mem_singletonList.mpr h))
  omega

/-- The project's generalized-heptagonal classification for every positive integer
in the residue classes zero and one modulo three. -/
theorem classification_of_mod_three_ne_two {n : ℕ} (hn : 0 < n) (hmod : n%3 ≠ 2) :
    0 < (heptagonalIndices n).ncard ∧ ((heptagonalIndices n).ncard = 1 ↔ n ∈ singletons) := by
  by_cases hu : n ≤ 20000
  · exact prefix_classification hn hu
  have hbig : 2 ≤ (heptagonalIndices n).ncard := by
    rcases (show n%3=0 ∨ n%3=1 by omega) with h|h
    · exact two_representations_zero (by omega) h
    · exact two_representations_one (by omega) h
  have hex := above_singletons (by omega : 20000 < n)
  exact ⟨by omega, ⟨by omega, fun h => False.elim (hex h)⟩⟩

theorem zero_classification {n : ℕ} (hn : 0 < n) (hmod : n%3=0) :
    0 < (heptagonalIndices n).ncard ∧ ((heptagonalIndices n).ncard = 1 ↔ n ∈ singletons) :=
  classification_of_mod_three_ne_two hn (by omega)

/-- The exact residual question asks for two indices in a single progression. -/
theorem conjectureOne_iff_remaining : conjectureOne ↔
    ∀ n : ℕ, 20000 < n → n%3=2 → 2 ≤ (heptagonalIndices n).ncard := by
  constructor
  · intro h n hn _
    obtain ⟨hp,hs⟩ := h n (by omega)
    have hh : (heptagonalIndices n).ncard ≠ 1 := fun he => above_singletons hn (hs.mp he)
    omega
  · intro h n hn
    by_cases hu : n ≤ 20000
    · exact prefix_classification hn hu
    by_cases hr : n%3=2
    · have hbig := h n (by omega) hr
      have hex := above_singletons (by omega : 20000 < n)
      exact ⟨by omega, ⟨by omega, fun h => False.elim (hex h)⟩⟩
    · exact classification_of_mod_three_ne_two hn hr

end A336431

#print axioms A336431.prefix_classification
#print axioms A336431.zero_classification

#print axioms A336431.classification_of_mod_three_ne_two

#print axioms A336431.conjectureOne_iff_remaining
