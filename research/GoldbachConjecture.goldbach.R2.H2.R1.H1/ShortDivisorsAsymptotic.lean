import MainTermAsymptotic
import MainShortDivisors
import BVProjectConclusion

/-! Combine the two unconditional estimates at the same even input. -/
namespace OMA.GoldbachMainTerm
open Filter Finset

theorem eventual_short_divisors : ∀ᶠ n : ℕ in atTop, Even n →
    (4/5:ℝ)*n < -(∑ d ∈ (Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter
      (fun d => Nat.Coprime d n),
      (ArithmeticFunction.moebius d : ℝ)*Real.log d *
      ∑ x ∈ (Icc 1 (n-2)).filter (fun x => x.Prime ∧ x.Coprime n ∧ d∣n-x),
        Real.log x) := by
  filter_upwards [eventual_catalogue_H1, OMA.GoldbachProgression.BV.eventual_catalogue_H2,
    eventually_gt_atTop 0] with n hm he hn hEven
  exact short_divisors_of_bounds n hn (hm hEven) (he hEven)

end OMA.GoldbachMainTerm
#print axioms OMA.GoldbachMainTerm.eventual_short_divisors
