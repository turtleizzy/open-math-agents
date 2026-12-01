import MainShortDivisors
import MainTermMillion
import FullFinite

/-! Finite branch of the upstream R2 second subgoal, obtained from the two
separately certified estimates for the same 475,000 even inputs. -/
namespace OMA.GoldbachMainTerm
open Finset

theorem short_divisors_through_million {n : ℕ} (hn : 50000<n) (hN : n≤1000000)
    (he : Even n) : (4/5:ℝ)*n < -(∑ d ∈
      (Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ)*Real.log d *
      ∑ x ∈ (Icc 1 (n-2)).filter (fun x => x.Prime ∧ x.Coprime n ∧ d∣n-x), Real.log x) :=
  short_divisors_of_bounds n (by omega) (main_term_through_million hn hN he)
    (GoldbachFinite.all_finite_inputs n hn hN he)

/-- The exact upstream short-divisor target now only needs the infinite range. -/
theorem project_short_divisors_of_remaining
    (h : ∀ n : ℕ, 1000000<n → Even n → (4/5:ℝ)*n < -(∑ d ∈
      (Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun d => d.Coprime n),
      (ArithmeticFunction.moebius d : ℝ)*Real.log d *
      ∑ x ∈ (Icc 1 (n-2)).filter (fun x => x.Prime ∧ x.Coprime n ∧ d∣n-x), Real.log x)) :
    OMA.R_GoldbachConjecture_goldbach_R2.H2 := by
  intro n hn he
  rcases le_or_gt n 1000000 with hN | hN
  · exact short_divisors_through_million hn hN he
  · exact h n hN he

#print axioms short_divisors_through_million
#print axioms project_short_divisors_of_remaining
end OMA.GoldbachMainTerm
