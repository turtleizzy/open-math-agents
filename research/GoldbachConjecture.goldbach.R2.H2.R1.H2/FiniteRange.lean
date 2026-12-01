import CertifiedWindowRows
import WindowRange51000

/-! Numerical interval proved for the exact finite branch of the Goldbach
progression estimate. The second theorem substitutes this interval into the
official statement and displays the remaining finite task. -/
namespace GoldbachFinite
open Finset

theorem verified_50002_51000 {n : ℕ} (hn : 50000<n) (hN : n≤51000) (he : Even n) :
    (∑ d ∈ (Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun d => d.Coprime n),
      |(ArithmeticFunction.moebius d : ℝ)| * Real.log d *
        |(∑ p ∈ (Icc 1 (n-2)).filter (fun p => Nat.Prime p ∧ p.Coprime n ∧ d ∣ n-p),
           Real.log (p:ℝ)) - n/(d.totient:ℝ)|) ≤ (1:ℝ)/5*n :=
  window_range_51000 certified_window_rows hn hN he

theorem official_finite_H1_of_remaining
    (h : ∀ n : ℕ, 51000<n → n≤1000000 → Even n → filteredWeight n ≤ (1/5:ℝ)*n) :
    OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1.H1 := by
  intro n hn hN he
  by_cases hsmall : n≤51000
  · exact verified_50002_51000 hn hsmall he
  · exact h n (by omega) hN he

#print axioms GoldbachFinite.verified_50002_51000
#print axioms GoldbachFinite.official_finite_H1_of_remaining
end GoldbachFinite
