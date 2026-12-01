import BVProjectConclusion
import FullFinite

namespace OMA.GoldbachProgression.BV
open Filter

/-- The inequalities in the catalogue and the analytic proof agree by definition. -/
theorem catalogue_iff_project :
    OMA.R_GoldbachConjecture_goldbach_R2_H2_R1.H2 ↔
      ∀ n : ℕ, 50000<n → Even n → projectError n ≤ (1:ℝ)/5*n := Iff.rfl

/-- Every possible counterexample lies strictly between one million and a
finite upper endpoint. The analytic argument does not give that endpoint a value. -/
theorem remaining_window :
    ∃ M : ℕ, 1000000 ≤ M ∧
      (∀ n : ℕ, 50000<n → Even n → ¬ projectError n ≤ (1:ℝ)/5*n →
        1000000<n ∧ n<M) ∧
      (OMA.R_GoldbachConjecture_goldbach_R2_H2_R1.H2 ↔
        ∀ n : ℕ, 1000000<n → n<M → Even n → projectError n ≤ (1:ℝ)/5*n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp eventual_catalogue_H2
  let M := max N 1000000
  have exceptions {n : ℕ} (hn : 50000<n) (he : Even n) (h : ¬ projectError n ≤ (1:ℝ)/5*n) :
      1000000<n ∧ n<M := by
    constructor
    · by_contra! hb
      exact h (GoldbachFinite.all_finite_inputs n hn hb he)
    · by_contra! hb
      exact h (hN n (le_trans (le_max_left ..) hb) he)
  refine ⟨M, le_max_right .., fun n hn he h => exceptions hn he h, ?_⟩
  constructor
  · intro h n hn _ he
    exact h n (by omega) he
  · intro h n hn he
    by_contra bad
    obtain ⟨hl,hu⟩ := exceptions hn he bad
    exact bad (h n hl hu he)

theorem finite_exceptional_set :
    {n : ℕ | 50000<n ∧ Even n ∧ ¬ projectError n ≤ (1:ℝ)/5*n}.Finite := by
  obtain ⟨M,_,hM,_⟩ := remaining_window
  apply (Set.finite_Iio M).subset
  rintro n ⟨hn,he,h⟩
  exact (hM n hn he h).2

end OMA.GoldbachProgression.BV

#print axioms OMA.GoldbachProgression.BV.catalogue_iff_project
#print axioms OMA.GoldbachProgression.BV.remaining_window
#print axioms OMA.GoldbachProgression.BV.finite_exceptional_set
