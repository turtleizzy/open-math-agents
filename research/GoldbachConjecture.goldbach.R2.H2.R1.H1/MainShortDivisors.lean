import MainFiniteWeights

/-! Pointwise form of the catalogue's R2.H2.R1 main-term decomposition. The
universal parent theorem is implemented by @nisbenz in the upstream reduction.
This version isolates the two numerical statements at a single even input. -/

namespace OMA.GoldbachMainTerm
open Finset

theorem short_divisors_of_bounds (n : ℕ) (hn : 0<n)
    (hmain : (1 : ℝ) < -(∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d / d.totient))
    (herror : (∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),
      |(ArithmeticFunction.moebius d : ℝ)| * Real.log d *
      |(∑ x ∈ (Icc 1 (n-2)).filter (fun x => x.Prime ∧ x.Coprime n ∧ d∣n-x),
        Real.log x) - (n:ℝ) / d.totient|) ≤ (1/5:ℝ)*n) :
    (4/5:ℝ)*n < -(∑ d ∈ (Icc 1 (mainCut n)).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ)*Real.log d *
      ∑ x ∈ (Icc 1 (n-2)).filter (fun x => x.Prime ∧ x.Coprime n ∧ d∣n-x), Real.log x) := by
  let S := (Icc 1 (mainCut n)).filter (fun d => d.Coprime n)
  let w (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℝ)*Real.log d
  let f (d : ℕ) : ℝ := ∑ x ∈ (Icc 1 (n-2)).filter (fun x => x.Prime ∧ x.Coprime n ∧ d∣n-x), Real.log x
  have hstep : (∑ d ∈ S, w d*f d) - (n:ℝ)*(∑ d ∈ S, w d/d.totient) ≤
      ∑ d ∈ S, |(ArithmeticFunction.moebius d : ℝ)| * Real.log d * |f d - n/d.totient| := by
    rw [mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro d _
    calc
      _ = w d*(f d-n/d.totient) := by ring
      _ ≤ |w d*(f d-n/d.totient)| := le_abs_self _
      _ = _ := by simp only [w,abs_mul, abs_of_nonneg (Real.log_natCast_nonneg d)]
  have hprod := mul_lt_mul_of_pos_left hmain (by exact_mod_cast hn : (0:ℝ)<n)
  change (n:ℝ)*1 < (n:ℝ)*(-(∑ d ∈ S, w d/d.totient)) at hprod
  change (∑ d ∈ S, |(ArithmeticFunction.moebius d : ℝ)| * Real.log d * |f d-n/d.totient|) ≤ _ at herror
  change (4/5:ℝ)*n < -(∑ d ∈ S,w d*f d)
  linarith

#print axioms short_divisors_of_bounds
end OMA.GoldbachMainTerm
