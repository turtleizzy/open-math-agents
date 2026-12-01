import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1
import Mathlib

/-! The fourth-root cutoff is at least 100 beyond 100,000,000. The short-divisor
cutoff is consequently at least 1000, which gives the required error bound. -/

theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1.H2 := by
  intro n hn _
  let q := Nat.sqrt (Nat.sqrt n)
  have hq : 100 ≤ q := by
    change 100 ≤ Nat.sqrt (Nat.sqrt n)
    rw [Nat.le_sqrt,Nat.le_sqrt]
    omega
  have hq4 : q^4 ≤ n := by
    calc
      q^4 = (q^2)^2 := by ring
      _ ≤ (Nat.sqrt n)^2 := by gcongr; exact Nat.sqrt_le' _
      _ ≤ _ := Nat.sqrt_le' _
  have hD : 1000 ≤ Nat.sqrt (n/q) := by
    apply Nat.le_sqrt.mpr
    apply (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr
    have h3 : 100^3 ≤ q^3 := by gcongr
    calc
      _ ≤ q^3*q := by gcongr; omega
      _ = q^4 := by ring
      _ ≤ _ := hq4
  change 10 / Real.sqrt (Nat.sqrt (n/q) : ℝ) ≤ 0.32
  have hr : (1000 : ℝ) ≤ Nat.sqrt (n/q) := by exact_mod_cast hD
  have hpos : (0 : ℝ) < Real.sqrt (Nat.sqrt (n/q) : ℝ) := Real.sqrt_pos.mpr (by linarith)
  apply (div_le_iff₀ hpos).mpr
  nlinarith [Real.sq_sqrt (by linarith : (0:ℝ) ≤ Nat.sqrt (n/q))]
