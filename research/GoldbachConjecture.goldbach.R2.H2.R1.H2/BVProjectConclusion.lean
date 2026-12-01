import BVProjectTail
import BVVerifiedInputs

namespace OMA.GoldbachProgression.BV

open Filter

/-- The Goldbach project's exact coprime-filtered weighted progression error
saves every fixed power of the logarithm at its prescribed square-root cutoff. -/
theorem weighted_error_log_saving (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, Even n →
      projectError n * (Real.log n)^k ≤ C*n :=
  project_error_log_saving verified_center verified_global k

/-- The eventual version of GoldbachConjecture.goldbach.R2.H2.R1.H2,
with every filter, endpoint, weight and the constant unfolded. -/
theorem eventual_catalogue_H2 :
    ∀ᶠ n : ℕ in atTop, Even n →
    (∑ d ∈ (Finset.Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun d => Nat.Coprime d n),
      |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) *
        |(∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ (n - x)),
            Real.log (x : ℝ)) - (n : ℝ) / (Nat.totient d : ℝ)|) ≤ (1 : ℝ) / 5 * n :=
  eventually_project_fifth (weighted_error_log_saving 1)

/-- Some finite interval from the catalogue cutoff through an endpoint at least
one million suffices to decide the full claim. -/
theorem finite_remaining_interval :
    ∃ N : ℕ, 1000000 ≤ N ∧
      ((∀ n : ℕ, 50000 < n → n ≤ N → Even n → projectError n ≤ (1:ℝ)/5*n) ↔
        ∀ n : ℕ, 50000 < n → Even n → projectError n ≤ (1:ℝ)/5*n) := by
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp eventual_catalogue_H2
  refine ⟨max M 1000000, le_max_right _ _, ?_, fun h n hn _ => h n hn⟩
  intro h n hn he
  by_cases hcut : n ≤ max M 1000000
  · exact h n hn hcut he
  · exact hM n (by omega) he

#print axioms finite_remaining_interval
#print axioms weighted_error_log_saving
#print axioms eventual_catalogue_H2

end OMA.GoldbachProgression.BV
