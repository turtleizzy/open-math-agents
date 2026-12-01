import FixedMainLimit
import FixedCoefficientLimit
import BaseMoment
import UniformTransfer

/-! The exact catalogue main term exceeds one for all sufficiently large
even inputs. The common threshold is existential. -/
namespace OMA.GoldbachMainTerm
open Filter Finset

theorem eventual_catalogue_H1 : ∀ᶠ n : ℕ in atTop, Even n →
    (1 : ℝ) < -(∑ d ∈ (Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter
      (fun d => Nat.Coprime d n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) / (Nat.totient d : ℝ)) := by
  have hm : (1:ℝ) < ∑' r : ℕ, tailKernel 2 r := lt_of_lt_of_le (by norm_num : (1:ℝ)<9/8) base_kernel_mass_margin
  have h := eventual_mainTerm_of_base hm (fixed_main_limit base_kernel_log_summable)
    (fixed_coefficient_limit base_kernel_log_summable)
  filter_upwards [h] with n hn he
  simpa only [mainTerm_eq_project, mainCut] using hn he

end OMA.GoldbachMainTerm
#print axioms OMA.GoldbachMainTerm.eventual_catalogue_H1
