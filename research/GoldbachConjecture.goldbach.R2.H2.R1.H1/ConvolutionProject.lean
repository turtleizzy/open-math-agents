import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1
import ConvolutionEuler
import ConvolutionTail

/-! # Exact interfaces with the catalogue’s short-divisor Goldbach main term. -/

namespace OMA.GoldbachMainTerm

open Finset

/-- Translate the catalogue's H1 proposition to the present main term without changing
its cutoff, the coprimality filter, the threshold, or its parity restriction. -/
theorem project_H1_iff_mainTerm :
    OMA.R_GoldbachConjecture_goldbach_R2_H2_R1.H1 ↔
      ∀ n : ℕ, 50000 < n → Even n →
        (1 : ℝ) < mainTerm n (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))) := by
  unfold OMA.R_GoldbachConjecture_goldbach_R2_H2_R1.H1
  simp only [mainTerm_eq_project]

/-- The catalogue statement expressed through any chosen divisor B(n) of each input n. -/
theorem project_H1_iff_positive (B : ℕ → ℕ) (hB : ∀ n, B n ∣ n) :
    OMA.R_GoldbachConjecture_goldbach_R2_H2_R1.H1 ↔
      ∀ n : ℕ, 50000 < n → Even n →
        let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
        (1 : ℝ) < ∑ r ∈ Ioc 0 D, extraKernel (B n) n r *
          (mainTerm (B n) (D/r) - Real.log r * coefficientSum (B n) (D/r)) := by
  rw [project_H1_iff_mainTerm]
  constructor
  · intro h n hn he
    dsimp only
    rw [← mainTerm_convolution (hB n)]
    exact h n hn he
  · intro h n hn he
    rw [mainTerm_convolution (hB n)]
    exact h n hn he

/-- A re-expression of the complete catalogue hypothesis by the signed convolution. -/
theorem project_H1_iff_tail :
    OMA.R_GoldbachConjecture_goldbach_R2_H2_R1.H1 ↔
      ∀ n : ℕ, 50000 < n → Even n →
        let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
        (1 : ℝ) < ∑ r ∈ Ioc 0 D, tailKernel n r *
          (smoothedHarmonicMoebius D r - Real.log D *
            ∑ j ∈ Ioc 0 (D/r), (ArithmeticFunction.moebius j : ℝ) / j) := by
  rw [project_H1_iff_mainTerm]
  simp only [mainTerm_tail_smoothed]

end OMA.GoldbachMainTerm
