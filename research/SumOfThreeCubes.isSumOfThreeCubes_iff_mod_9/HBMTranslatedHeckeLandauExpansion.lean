import HBMTranslatedHeckeLandauWide

/-! The logarithmic derivative is a sum of simple fractions at the zeros
in the disk, with multiplicity, plus a holomorphic term bounded by Jensen
and the maximum principle. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeLandauExpansion
open NumberField Complex Set Filter Metric Finset HBMTranslatedHeckeLandauFactor HBMTranslatedHeckeLandauEstimate
open scoped Classical Topology

theorem factor_derivative {f : ℂ→ℂ} (af : AnalyticOnNhd ℂ f outer) {z : ℂ}
    (nz : ∀ u∈roots f,z≠u) : logDeriv (factors f) z=∑ u∈roots f,(mult f u:ℂ)/(z-u) := by
  have eq : factors f=fun w => ∏ u∈roots f,(w-u)^mult f u := funext (factor_prod af)
  rw [eq,logDeriv_prod]
  · apply sum_congr rfl;intro u hu
    rw [logDeriv_fun_pow (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w-u) z),logDeriv_apply,
      show deriv (fun w : ℂ => w-u) z=1 from ((hasDerivAt_id z).sub_const u).deriv];ring
  · exact fun u hu => pow_ne_zero _ (sub_ne_zero.2 (nz u hu))
  · intro u _;fun_prop

theorem estimate {f : ℂ→ℂ} (af : AnalyticOnNhd ℂ f outer) (fz : f 0≠0) {M : ℝ} (mp : 1≤M)
    (hb : ∀ w∈outer,‖f w‖≤M) {z : ℂ} (sz : ‖z‖≤9/32) {h : ℝ} (hp : 0<h)
    (sep : ∀ u∈roots f,h≤‖z-u‖) :
    ‖logDeriv f z‖≤(total f:ℝ)/h+704*(1+Real.log (M/‖f 0‖)+(total f:ℝ)*Real.log 8) := by
  obtain ⟨g,ag,gn,eq,b⟩ := HBMTranslatedHeckeLandauWide.wide_bound af fz mp hb
  have zo : z∈ball 0 (1/2:ℝ) := mem_ball_zero_iff.2 (by linarith)
  have zi : z∈HBMTranslatedHeckeLandauFactor.inner := mem_closedBall_zero_iff.2 (by linarith)
  have zwo : z∈outer := ball_subset_closedBall zo
  have nz (u : ℂ) (hu : u∈roots f) : z≠u := sub_ne_zero.1 (norm_pos_iff.1 (hp.trans_le (sep u hu)))
  have fn : factors f z≠0 := by rw [factor_prod af];exact prod_ne_zero_iff.2 (fun u hu => pow_ne_zero _ (sub_ne_zero.2 (nz u hu)))
  have nh : f =ᶠ[𝓝 z] fun v => factors f v*g v := by
    filter_upwards [isOpen_ball.mem_nhds zo] with v hv using eq v (ball_subset_closedBall hv)
  rw [(logDeriv_congr_nhds nh).eq_of_nhds,logDeriv_mul _ fn (gn z zi)
    ((Function.FactorizedRational.analyticAt (nonnegative af z)).differentiableAt)
    (ag z zwo).differentiableAt,factor_derivative af nz]
  apply (norm_add_le _ _).trans
  apply add_le_add _ (b z sz)
  apply (norm_sum_le _ _).trans
  rw [total,Nat.cast_sum,Finset.sum_div]
  apply sum_le_sum;intro u hu
  rw [norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp (sep u hu)

#print axioms factor_derivative
#print axioms estimate
end ThreeCubesResearch.HBMTranslatedHeckeLandauExpansion
