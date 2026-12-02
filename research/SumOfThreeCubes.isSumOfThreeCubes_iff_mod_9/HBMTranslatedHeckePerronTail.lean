import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic

/-! Explicit two-sided truncation of a vertical integral with quadratic
decay, valid for a general complex-valued integrable function. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePerronTail
open MeasureTheory Set Filter
open scoped Interval Topology Classical

def weight (y : ℝ) := (1+y^2)⁻¹
def mass := ∫ y : ℝ,weight y

theorem weight_integrable : Integrable weight := integrable_inv_one_add_sq
theorem mass_nonneg : 0≤mass := integral_nonneg (fun y => by dsimp [weight];positivity)

theorem one_tail {f : ℝ→ℂ} (fi : Integrable f) {A T : ℝ} (ap : 0≤A) (tp : 0<T)
    (bound : ∀ y,‖f y‖≤A*weight y) : ‖∫ y in Ioi T,f y‖≤A/T := by
  apply (norm_integral_le_integral_norm _).trans
  have powint := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) tp
  apply (setIntegral_mono_on fi.norm.integrableOn (powint.const_mul A) measurableSet_Ioi
    (fun y (hy : T<y) => (bound y).trans (show A*weight y≤A*y^(-2:ℝ) by
      apply mul_le_mul_of_nonneg_left _ ap
      rw [Real.rpow_neg (tp.trans hy).le,Real.rpow_two,weight]
      apply inv_anti₀ (sq_pos_of_pos (tp.trans hy))
      linarith))).trans_eq
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) tp]
  norm_num [Real.rpow_neg_one,div_eq_mul_inv]

theorem truncate {f : ℝ→ℂ} (fi : Integrable f) {A T : ℝ} (ap : 0≤A) (tp : 0<T)
    (bound : ∀ y,‖f y‖≤A*weight y) :
    ‖∫ y,f y‖≤‖∫ y in -T..T,f y‖+2*A/T := by
  have right := one_tail fi ap tp bound
  have left := one_tail fi.comp_neg ap tp (fun y => (bound (-y)).trans_eq (by simp [weight]))
  rw [integral_comp_neg_Ioi] at left
  let l:=∫ y in Iic (-T),f y
  let m:=∫ y in -T..T,f y
  let r:=∫ y in Ioi T,f y
  have eq : (∫ y,f y)=l+m+r := by
    have i:=intervalIntegral.integral_Iic_sub_Iic (f:=f) (a:=-T) (b:=T) fi.integrableOn fi.integrableOn
    have j:=intervalIntegral.integral_Iic_add_Ioi (f:=f) (b:=T) fi.integrableOn fi.integrableOn
    dsimp only [l,m,r];linear_combination j.symm - i.symm
  rw [eq]
  change ‖l+m+r‖≤‖m‖+2*A/T
  change ‖l‖≤A/T at left
  change ‖r‖≤A/T at right
  rw [mul_div_assoc]
  linarith [norm_add_le (l+m) r,norm_add_le l m]

theorem head {f : ℝ→ℂ} {A T : ℝ} (ap : 0≤A) (tp : 0≤T)
    (bound : ∀ y∈Icc (-T) T,‖f y‖≤A*weight y) :
    ‖∫ y in -T..T,f y‖≤A*mass := by
  have h : -T≤T := by linarith
  have ig := weight_integrable.const_mul A
  apply (intervalIntegral.norm_integral_le_of_norm_le h (Eventually.of_forall
    (fun y (hy : y∈Ioc (-T) T) => bound y ⟨hy.1.le,hy.2⟩)) ig.intervalIntegrable).trans
  rw [intervalIntegral.integral_of_le h,integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ ap
  exact setIntegral_le_integral weight_integrable (Eventually.of_forall (fun y => by dsimp [weight];positivity))

#print axioms truncate
#print axioms head
end ThreeCubesResearch.HBMTranslatedHeckePerronTail
