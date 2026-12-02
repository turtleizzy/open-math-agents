import HBMTranslatedHeckeRealLine
import HBMTranslatedHeckeRightVertical

/-! Separation of the exact pole term from the actual principal Euler
logarithmic derivative on the right half-plane, uniformly in the modulus. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePrincipalRight
open NumberField Complex Filter HBMTranslatedIdealCounting HBMTranslatedHeckePositivity
  HBMTranslatedHeckePrincipalOmittedContinuation HBMTranslatedHeckeRealLine
open scoped Classical nonZeroDivisors Topology
variable {K : Type*} [Field K] [NumberField K]

theorem ne (deg : Module.finrank ℚ K=3) (Q : NZ K) {s : ℂ} (sp : 1<s.re) : regularized deg Q s≠0 := by
  rw [agrees deg Q s sp];exact mul_ne_zero (sub_ne_zero.2 (fun e => by rw [e] at sp;norm_num at sp))
    (HBMTranslatedHeckeEuler.euler _ (omitted_norm Q.val 1) sp).2

theorem derivative (deg : Module.finrank ℚ K=3) (Q : NZ K) {s : ℂ} (sp : 1<s.re) :
    logDeriv (regularized deg Q) s=(s-1)⁻¹+logDeriv (productValue (imprimitive Q.val 1)) s := by
  have loc : logDeriv (principal deg Q) s=logDeriv (productValue (imprimitive Q.val 1)) s := by
    apply Filter.EventuallyEq.eq_of_nhds
    apply logDeriv_congr_nhds
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds sp] with w hw
    exact principal_euler deg Q hw
  have n : s-1≠0 := sub_ne_zero.2 (fun e => by rw [e] at sp;norm_num at sp)
  have id : logDeriv (fun z : ℂ => z-1) s=(s-1)⁻¹ := by
    rw [logDeriv_apply,show deriv (fun z : ℂ => z-1) s=1 from ((hasDerivAt_id s).sub_const 1).deriv,one_div]
  rw [←loc]
  change logDeriv (regularized deg Q) s=(s-1)⁻¹+logDeriv (fun z : ℂ => regularized deg Q z/(z-1)) s
  have ld : logDeriv (fun z : ℂ => regularized deg Q z/(z-1)) s=logDeriv (regularized deg Q) s-logDeriv (fun z : ℂ => z-1) s :=
    logDeriv_div s (ne deg Q sp) n (regular_at deg Q s (by linarith)) (show DifferentiableAt ℂ (fun z : ℂ => z-1) s from differentiableAt_id.sub_const 1)
  rw [ld,id];ring

theorem bound (deg : Module.finrank ℚ K=3) :
    ∃ D ε : ℝ,0<D ∧ 0<ε ∧ ∀ (Q : NZ K) (δ : ℝ),0<δ → δ<ε → δ≤1 →
      ∀ s : ℂ,1+δ≤ s.re → ‖logDeriv (regularized deg Q) s‖≤D/δ^2 := by
  obtain ⟨D,ε,dp,ep,right⟩:=HBMTranslatedHeckeRightVertical.right K
  refine ⟨D+1,ε,by linarith,ep,?_⟩
  intro Q δ δp δe δ1 s lo
  have d:=right _ (omitted_norm Q.val 1) δ δp δe s lo
  have per : δ≤‖s-1‖ := by have:=Complex.re_le_norm (s-1);simp only [Complex.sub_re,Complex.one_re] at this;linarith
  have ds : δ^2≤‖s-1‖ := (by nlinarith [mul_nonneg δp.le (sub_nonneg.2 δ1)] : δ^2≤δ).trans per
  rw [derivative deg Q (by linarith)]
  apply (norm_add_le _ _).trans
  rw [norm_inv,←one_div]
  calc
    _ ≤ 1/δ^2+D/δ^2 := add_le_add (div_le_div_of_nonneg_left zero_le_one (by positivity) ds) d
    _ = _ := by ring

#print axioms derivative
#print axioms bound
end ThreeCubesResearch.HBMTranslatedHeckePrincipalRight
