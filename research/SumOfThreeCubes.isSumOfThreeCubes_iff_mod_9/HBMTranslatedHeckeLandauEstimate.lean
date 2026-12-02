import HBMTranslatedHeckeLandauFactor
import HBMTranslatedHeckeLandauDisk

/-! Jensen's count and the maximum principle give a logarithmic growth
bound for the zero-removed factor on the inner disk, uniformly over
all holomorphic functions satisfying the displayed boundary bound. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeLandauEstimate
open Complex Set Filter Metric MeromorphicOn Function Finset HBMTranslatedHeckeLandauFactor
open scoped Classical Topology

def roots (f : ℂ→ℂ) : Finset ℂ := (finite_support f).toFinset
def mult (f : ℂ→ℂ) (u : ℂ) := (zeros f u).toNat
def total (f : ℂ→ℂ) := ∑ u∈roots f,mult f u

theorem mem_inner {f : ℂ→ℂ} {u : ℂ} (h : u∈roots f) : u∈HBMTranslatedHeckeLandauFactor.inner :=
  (zeros f).supportWithinDomain ((finite_support f).mem_toFinset.1 h)

theorem factor_prod {f : ℂ→ℂ} (af : AnalyticOnNhd ℂ f outer) (w : ℂ) :
    factors f w=∏ u∈roots f,(w-u)^mult f u := by
  unfold factors
  rw [finprod_eq_prod_of_mulSupport_subset (s:=roots f)]
  · simp only [Finset.prod_apply,Pi.pow_apply]
    apply prod_congr rfl;intro u _
    rw [mult,←zpow_natCast,Int.toNat_of_nonneg (nonnegative af u)]
  · rw [FactorizedRational.mulSupport]
    exact fun _ h => (finite_support f).mem_toFinset.2 h

theorem outer_lower {f : ℂ→ℂ} (af : AnalyticOnNhd ℂ f outer) (w : ℂ) (hw : ‖w‖=1/2) :
    (1/8:ℝ)^total f ≤ ‖factors f w‖ := by
  rw [factor_prod af,norm_prod,total,←prod_pow_eq_pow_sum]
  apply prod_le_prod (fun _ _ => by positivity)
  intro u hu
  rw [norm_pow]
  have su : ‖u‖≤3/8 := mem_closedBall_zero_iff.1 (mem_inner hu)
  have tri := norm_add_le (w-u) u
  rw [sub_add_cancel,hw] at tri
  gcongr
  linarith

theorem center_upper {f : ℂ→ℂ} (af : AnalyticOnNhd ℂ f outer) : ‖factors f 0‖≤1 := by
  rw [factor_prod af,norm_prod]
  apply prod_le_one (fun _ _ => norm_nonneg _)
  intro u hu
  rw [zero_sub,norm_pow,norm_neg]
  apply pow_le_one₀ (norm_nonneg _) (by linarith [mem_closedBall_zero_iff.1 (mem_inner hu)])

theorem total_le {f : ℂ→ℂ} (af : AnalyticOnNhd ℂ f outer) (fz : f 0≠0) {M : ℝ} (mp : 1≤M)
    (hb : ∀ w∈sphere 0 (1/2:ℝ),‖f w‖≤M) :
    (total f:ℝ)≤Real.log (M/‖f 0‖)/Real.log (4/3) := by
  have ha : AnalyticOnNhd ℂ f (closedBall 0 |(1/2:ℝ)|) := by norm_num;exact af
  have j := AnalyticOnNhd.sum_divisor_le (r:=(3/8:ℝ)) (R:=(1/2:ℝ)) (by norm_num) (by norm_num) mp ha fz (by rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)];exact hb)
  rw [abs_of_pos (by norm_num : (0:ℝ)<3/8),show (1/2:ℝ)/(3/8)=4/3 by norm_num] at j
  change ((∑ᶠ u,zeros f u : ℤ):ℝ)≤_ at j
  rw [finsum_eq_sum_of_support_subset _ (show (zeros f).support⊆(roots f:Set ℂ) from fun _ h => (finite_support f).mem_toFinset.2 h)] at j
  apply le_trans _ j
  apply le_of_eq
  simp only [total,Nat.cast_sum,Int.cast_sum]
  apply sum_congr rfl;intro u _
  rw [mult,←Int.cast_natCast,Int.toNat_of_nonneg (nonnegative af u)]

theorem bound {f : ℂ→ℂ} (af : AnalyticOnNhd ℂ f outer) (fz : f 0≠0) {M : ℝ} (mp : 1≤M)
    (hb : ∀ w∈outer,‖f w‖≤M) :
    ∃ g : ℂ→ℂ,AnalyticOnNhd ℂ g outer ∧ (∀ w∈HBMTranslatedHeckeLandauFactor.inner,g w≠0) ∧
      (∀ w∈outer,f w=factors f w*g w) ∧
      ∀ z : ℂ,‖z‖≤1/4 → ‖logDeriv g z‖≤
        320*(1+Real.log (M/‖f 0‖)+(total f:ℝ)*Real.log 8) := by
  obtain ⟨g,ag,nz,eq⟩ := remove af fz
  have lower : ‖f 0‖≤‖g 0‖ := by
    rw [eq 0 origin,norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) (center_upper af)
  have gp : 0<‖g 0‖ := (norm_pos_iff.2 fz).trans_le lower
  have big (w : ℂ) (wo : w∈outer) : ‖g w‖≤M*8^total f := by
    have cl : closure (ball (0:ℂ) (1/2:ℝ))=outer := closure_ball _ (by norm_num)
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x:=(0:ℂ)) (r:=(1/2:ℝ)))
      (DifferentiableOn.diffContOnCl (cl ▸ ag.differentiableOn)) _ (cl ▸ wo)
    intro v hv
    rw [frontier_ball (0:ℂ) (by norm_num : (1/2:ℝ)≠0)] at hv
    have vo : v∈outer := sphere_subset_closedBall hv
    have b:= hb v vo
    rw [eq v vo,norm_mul] at b
    have h:=mul_le_mul_of_nonneg_right (outer_lower af v (mem_sphere_zero_iff_norm.1 hv)) (norm_nonneg (g v))
    have h': (1/8:ℝ)^total f*‖g v‖≤M := h.trans b
    rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul] at h'
    exact (div_le_iff₀ (by positivity)).1 h'
  refine ⟨g,ag,nz,eq,?_⟩
  intro z hz
  have l := HBMTranslatedHeckeLandauDisk.derivative_bound (M:=M*8^total f)
    (ag.differentiableOn.mono (ball_subset_closedBall.trans subset))
    (fun w hw => nz w (ball_subset_closedBall hw))
    (fun w hw => big w (subset (ball_subset_closedBall hw))) z hz
  apply l.trans
  have fp := norm_pos_iff.2 fz
  have posM : 0<M := zero_lt_one.trans_le mp
  have up : (M*8^total f)/‖g 0‖≤(M*8^total f)/‖f 0‖ :=
    div_le_div_of_nonneg_left (by positivity) fp lower
  have h := Real.log_le_log (div_pos (by positivity) gp) up
  rw [Real.log_div (by positivity) fp.ne',Real.log_mul posM.ne' (by positivity),Real.log_pow] at h
  rw [Real.log_div posM.ne' fp.ne'];linarith

#print axioms total_le
#print axioms bound
end ThreeCubesResearch.HBMTranslatedHeckeLandauEstimate
