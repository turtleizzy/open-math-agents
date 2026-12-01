import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1

/-!
The elementary short-divisor main term on either side of one million.
The finite child admits a separate kernel-checked fixed-point certificate.

Credit: @turtleizzy
-/
namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R2

def H1 : Prop :=
  ∀ n : ℕ, 50000 < n → n ≤ 1000000 → Even n →
    (1 : ℝ) < -(∑ d ∈ (Finset.Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun d => Nat.Coprime d n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ))

def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n → Even n →
    (1 : ℝ) < -(∑ d ∈ (Finset.Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun d => Nat.Coprime d n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ))

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1.H1 := by
  intro hsmall hlarge n hn he
  rcases le_or_gt n 1000000 with h | h
  · exact hsmall n hn h he
  · exact hlarge n h he

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R2
