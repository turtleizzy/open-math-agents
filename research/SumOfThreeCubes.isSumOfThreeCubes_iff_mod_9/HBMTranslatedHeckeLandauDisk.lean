import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Tactic

/-! An explicit finite-radius logarithmic derivative estimate for the zero-free
factor in the Landau disk argument. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeLandauDisk
open Complex Set Metric

theorem disk_log {f : ℂ→ℂ} {R : ℝ} (rp : 0<R)
    (hd : DifferentiableOn ℂ f (ball 0 R)) (nz : ∀ z∈ball 0 R,f z≠0) :
    ∃ L : ℂ→ℂ,L 0=0 ∧ (∀ z∈ball 0 R,HasDerivAt L (logDeriv f z) z) ∧
      ∀ z∈ball 0 R,f z=f 0*exp (L z) := by
  have d : DifferentiableOn ℂ (logDeriv f) (ball 0 R) :=
    ((hd.analyticOnNhd isOpen_ball).deriv.differentiableOn).div hd nz
  obtain ⟨L,l0,ld⟩ := d.isExactOn_ball.with_val_at 0 0
  let E (z : ℂ) := exp (L z)
  have de : DifferentiableOn ℂ E (ball 0 R) := fun z hz =>
    ((ld z hz).cexp).differentiableAt.differentiableWithinAt
  have ne (z : ℂ) (_ : z∈ball 0 R) : E z≠0 := Complex.exp_ne_zero _
  have eq : EqOn (logDeriv f) (logDeriv E) (ball 0 R) := by
    intro z hz
    change _=deriv (fun w => exp (L w)) z/exp (L z)
    rw [((ld z hz).cexp).deriv];field_simp
  obtain ⟨a,_,ha⟩ := (logDeriv_eqOn_iff hd de isOpen_ball (convex_ball (0:ℂ) R).isPreconnected ne nz).1 eq
  have a0 := ha (mem_ball_self rp)
  change f 0=a*exp (L 0) at a0
  rw [l0,Complex.exp_zero,mul_one] at a0
  exact ⟨L,l0,ld,fun z hz => a0 ▸ ha hz⟩

theorem derivative_bound {f : ℂ→ℂ} {M : ℝ}
    (hd : DifferentiableOn ℂ f (ball 0 (3/8))) (nz : ∀ z∈ball 0 (3/8),f z≠0)
    (hb : ∀ z∈ball 0 (3/8),‖f z‖≤M) (z : ℂ) (sz : ‖z‖≤1/4) :
    ‖logDeriv f z‖≤320*(1+Real.log (M/‖f 0‖)) := by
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
  have bounded (w : ℂ) (sw : ‖w‖≤5/16) : ‖L w‖≤10*C := by
    have mem : w∈ball 0 (3/8:ℝ) := mem_ball_zero_iff.2 (by linarith)
    have b := Complex.borelCaratheodory_zero cp dl re (by norm_num) mem l0
    apply b.trans
    apply (div_le_iff₀ (by linarith : 0<3/8-‖w‖)).2
    nlinarith [mul_nonneg cp.le (sub_nonneg.2 sw)]
  have inside (w : ℂ) (hw : w∈ball z (1/16:ℝ)) : ‖w‖≤5/16 := by
    have dh : ‖w-z‖<1/16 := by simpa only [mem_ball,dist_eq_norm] using hw
    have h := norm_add_le (w-z) z
    rw [sub_add_cancel] at h;linarith
  have sub : ball z (1/16:ℝ)⊆ball 0 (3/8) := fun w hw =>
    mem_ball_zero_iff.2 (by linarith [inside w hw])
  have maps : MapsTo L (ball z (1/16)) (closedBall (L z) (20*C)) := by
    intro w hw;rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [bounded w (inside w hw),bounded z (by linarith)])
  have h := Complex.norm_deriv_le_div_of_mapsTo_ball (dl.mono sub) maps (by norm_num)
  rw [(ld z (sub (mem_ball_self (by norm_num)))).deriv] at h
  exact h.trans_eq (by ring)

#print axioms disk_log
#print axioms derivative_bound
end ThreeCubesResearch.HBMTranslatedHeckeLandauDisk
