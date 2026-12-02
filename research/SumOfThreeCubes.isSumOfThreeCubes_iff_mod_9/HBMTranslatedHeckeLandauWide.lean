import HBMTranslatedHeckeLandauEstimate

/-! The zero-removed logarithmic derivative up to radius 9/32.
This includes a neighborhood on both sides of the line one. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeLandauWide
open Complex Set Metric HBMTranslatedHeckeLandauFactor HBMTranslatedHeckeLandauEstimate
  HBMTranslatedHeckeLandauDisk
open scoped Classical
theorem wide_derivative {f : ℂ→ℂ} {M : ℝ}
    (hd : DifferentiableOn ℂ f (ball 0 (3/8))) (nz : ∀ z∈ball 0 (3/8),f z≠0)
    (hb : ∀ z∈ball 0 (3/8),‖f z‖≤M) (z : ℂ) (sz : ‖z‖≤9/32) :
    ‖logDeriv f z‖≤704*(1+Real.log (M/‖f 0‖)) := by
  obtain ⟨L,l0,ld,el⟩ := disk_log (by norm_num) hd nz
  let C := 1+Real.log (M/‖f 0‖)
  have m0 : (0:ℂ)∈ball 0 (3/8:ℝ) := mem_ball_self (by norm_num)
  have np : 0<‖f 0‖ := norm_pos_iff.2 (nz 0 m0)
  have one : 1≤M/‖f 0‖ := (one_le_div np).2 (hb 0 m0)
  have cp : 0<C := by dsimp [C];linarith [Real.log_nonneg one]
  have dl : DifferentiableOn ℂ L (ball 0 (3/8)) := fun w hw => (ld w hw).differentiableAt.differentiableWithinAt
  have re : MapsTo L (ball 0 (3/8)) {w | w.re≤C} := by
    intro w hw
    have h := hb w hw
    rw [el w hw,norm_mul,Complex.norm_exp] at h
    have h' : Real.exp (L w).re≤M/‖f 0‖ := (le_div_iff₀ np).2 (by rwa [mul_comm])
    have := Real.log_le_log (Real.exp_pos _) h'
    rw [Real.log_exp] at this
    change (L w).re≤1+Real.log (M/‖f 0‖);linarith
  have bounded (w : ℂ) (sw : ‖w‖≤11/32) : ‖L w‖≤22*C := by
    have mem : w∈ball 0 (3/8:ℝ) := mem_ball_zero_iff.2 (by linarith)
    have b := Complex.borelCaratheodory_zero cp dl re (by norm_num) mem l0
    apply b.trans
    apply (div_le_iff₀ (by linarith : 0<3/8-‖w‖)).2
    nlinarith [mul_nonneg cp.le (sub_nonneg.2 sw)]
  have inside (w : ℂ) (hw : w∈ball z (1/16:ℝ)) : ‖w‖≤11/32 := by
    have dh : ‖w-z‖<1/16 := by simpa only [mem_ball,dist_eq_norm] using hw
    have h := norm_add_le (w-z) z
    rw [sub_add_cancel] at h;linarith
  have sub : ball z (1/16:ℝ)⊆ball 0 (3/8) := fun w hw =>
    mem_ball_zero_iff.2 (by linarith [inside w hw])
  have maps : MapsTo L (ball z (1/16)) (closedBall (L z) (44*C)) := by
    intro w hw;rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [bounded w (inside w hw),bounded z (by linarith)])
  have h := Complex.norm_deriv_le_div_of_mapsTo_ball (dl.mono sub) maps (by norm_num)
  rw [(ld z (sub (mem_ball_self (by norm_num)))).deriv] at h
  exact h.trans_eq (by ring)

theorem wide_bound {f : ℂ→ℂ} (af : AnalyticOnNhd ℂ f outer) (fz : f 0≠0) {M : ℝ} (mp : 1≤M)
    (hb : ∀ w∈outer,‖f w‖≤M) :
    ∃ g : ℂ→ℂ,AnalyticOnNhd ℂ g outer ∧ (∀ w∈HBMTranslatedHeckeLandauFactor.inner,g w≠0) ∧
      (∀ w∈outer,f w=factors f w*g w) ∧
      ∀ z : ℂ,‖z‖≤9/32 → ‖logDeriv g z‖≤
        704*(1+Real.log (M/‖f 0‖)+(total f:ℝ)*Real.log 8) := by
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
  have l := wide_derivative (M:=M*8^total f)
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

#print axioms wide_bound
end ThreeCubesResearch.HBMTranslatedHeckeLandauWide
