import HBMTranslatedHeckePoleBound

/-! Two bounded-coefficient Euler products are comparable uniformly
throughout the open half-plane if the differing prime ideals have
summable reciprocal norms. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeEulerComparison
open Complex Finset NumberField HBMTranslatedIdealCounting HBMTranslatedHeckeEuler
  HBMTranslatedHeckePositivity Filter Topology
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

def discrepancy (a b : PrimeIdeals K→ℂ) (P : PrimeIdeals K) : ℝ :=
  if a P=b P then 0 else (norm K P.val:ℝ)⁻¹

theorem local_bound (a b : PrimeIdeals K→ℂ) (au : ∀ P,‖a P‖≤1) (bu : ∀ P,‖b P‖≤1)
    {s : ℂ} (hs : 1<s.re) (P : PrimeIdeals K) :
    ‖(1-localTerm a s P)⁻¹‖≤Real.exp (4*discrepancy a b P)*‖(1-localTerm b s P)⁻¹‖ := by
  by_cases eq : a P=b P
  · simp [discrepancy,eq,localTerm]
  let r : ℝ := (norm K P.val:ℝ)⁻¹
  have n2 : (2:ℝ)≤norm K P.val := by exact_mod_cast norm_gt_one P
  have rn : 0≤r := by dsimp [r];positivity
  have r2 : r≤1/2 := by dsimp [r];rw [←one_div];exact one_div_le_one_div_of_le (by norm_num) n2
  have sub (u : PrimeIdeals K→ℂ) (h : ∀ p,‖u p‖≤1) : ‖localTerm u s P‖≤r := by
    apply (factor_bound u h s P).trans
    change _≤(norm K P.val:ℝ)⁻¹
    rw [←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have low (u : PrimeIdeals K→ℂ) (h : ∀ p,‖u p‖≤1) : 1-r≤‖1-localTerm u s P‖ := by
    simpa using (sub_le_sub_left (sub u h) 1).trans (by simpa using norm_sub_norm_le (1:ℂ) (localTerm u s P))
  have lp : 0<1-r := by linarith
  have up : ‖1-localTerm b s P‖≤1+r := by
    have h := norm_sub_le (1:ℂ) (localTerm b s P)
    rw [norm_one] at h;linarith [sub b bu]
  rw [discrepancy,if_neg eq,norm_inv,norm_inv,←div_eq_mul_inv,←one_div]
  apply (div_le_div_iff₀ (lp.trans_le (low a au)) (lp.trans_le (low b bu))).2
  rw [one_mul]
  calc
    _ ≤ 1+r := up
    _ ≤ (1+4*r)*(1-r) := by nlinarith [mul_nonneg rn (show 0≤1-2*r by linarith)]
    _ ≤ Real.exp (4*r)*‖1-localTerm a s P‖ := by
      apply mul_le_mul _ (low a au) lp.le (Real.exp_nonneg _)
      linarith [Real.add_one_le_exp (4*r)]

theorem compare (a b : PrimeIdeals K→ℂ) (au : ∀ P,‖a P‖≤1) (bu : ∀ P,‖b P‖≤1)
    (sum : Summable (discrepancy a b)) {s : ℂ} (hs : 1<s.re) :
    ‖productValue a s‖≤Real.exp (4*∑' P,discrepancy a b P)*‖productValue b s‖ := by
  have ac := (euler a au hs).1
  have bc := (euler b bu hs).1
  rw [productValue,ac.tprod_eq,productValue,bc.tprod_eq]
  change Tendsto (fun S : Finset (PrimeIdeals K) => ∏ P∈S,(1-localTerm a s P)⁻¹) atTop _ at ac
  change Tendsto (fun S : Finset (PrimeIdeals K) => ∏ P∈S,(1-localTerm b s P)⁻¹) atTop _ at bc
  apply le_of_tendsto_of_tendsto' ac.norm (bc.norm.const_mul _)
  intro S
  rw [norm_prod,norm_prod]
  refine (prod_le_prod (fun _ _ => norm_nonneg _) (fun P _ => local_bound a b au bu hs P)).trans ?_
  rw [prod_mul_distrib,←Real.exp_sum,←mul_sum]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg (fun _ _ => norm_nonneg _))
  apply Real.exp_le_exp.2
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact sum.sum_le_tsum _ (fun P _ => by unfold discrepancy;split <;> positivity)

#print axioms compare
end ThreeCubesResearch.HBMTranslatedHeckeEulerComparison
