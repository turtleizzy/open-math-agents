import HBMTranslatedHeckePrincipalZeroFree
import HBMTranslatedHeckeContourBound

/-! Uniform bounds for the logarithmic derivative of the pole-cleared
principal Euler product just to the left of one. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePrincipalContourBound
open NumberField Complex Set Metric HBMTranslatedIdealCounting HBMTranslatedHeckePrincipalLandau
  HBMTranslatedHeckePrincipalOmittedContinuation HBMTranslatedHeckeLandauFactor
  HBMTranslatedHeckeLandauEstimate HBMTranslatedHeckeLandauHorizontal HBMTranslatedHeckeEulerCenter
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

theorem shift (Q : NZ K) (y : ℝ) {u : ℂ} (ui : u∈HBMTranslatedHeckeLandauFactor.inner) :
    (3+|y+u.im|)^3≤4*parameter Q y := by
  have d : ‖u‖≤3/8 := mem_closedBall_zero_iff.1 ui
  have nu := (Complex.abs_im_le_norm u).trans d
  have b : 3+|y+u.im|≤(5/4)*(3+|y|) := by linarith [abs_add_le y u.im,abs_nonneg y]
  have pow:=pow_le_pow_left₀ (by positivity) b 3
  have n : (1:ℝ)≤norm K Q := by exact_mod_cast positive Q
  have z:=le_mul_of_one_le_left (show 0≤(3+|y|)^3 by positivity) n
  exact pow.trans (by unfold parameter;rw [mul_pow];nlinarith [show 0≤(3+|y|)^3 by positivity])

theorem uniform (deg : Module.finrank ℚ K=3) :
    ∃ k C : ℝ,0<k ∧ 0<C ∧ ∀ (Q : NZ K) (y β : ℝ),let P:=parameter Q y
      1-k/(1+Real.log P)≤β → β≤1+1/32 →
      ‖logDeriv (regularized deg Q) ((β:ℂ)+I*y)‖≤C*(1+Real.log P)^2 := by
  obtain ⟨c,cp,free⟩:=HBMTranslatedHeckePrincipalZeroFree.omitted deg
  obtain ⟨k,kp,sc⟩:=HBMTranslatedHeckeContourDisk.scale cp
  obtain ⟨A,a1,dat⟩:=disk deg
  obtain ⟨C,cpos,bd⟩:=HBMTranslatedHeckeContourBound.budget a1 kp
  refine ⟨k,C,kp,cpos,?_⟩
  intro Q y β P bl bh
  let f (w : ℂ):=regularized deg Q (center y+w)
  let z:ℂ:=((β-5/4:ℝ):ℂ)
  let h:=k/(1+Real.log P)
  obtain ⟨M,m1,af,fz,hb,_,vm,vu⟩:=dat Q y
  have p1 : 1≤P:=parameter_pos Q y
  obtain ⟨hp,hs,hf⟩:=sc P p1
  change 0<h at hp
  change h≤1/64 at hs
  change 2*h≤c/(1+Real.log (4*P)) at hf
  have sz : ‖z‖≤9/32 := by
    dsimp [z];rw [Complex.norm_real,Real.norm_eq_abs,abs_le];change 1-h≤β at bl;constructor <;> linarith
  have cz : center y+z=(β:ℂ)+I*y := by dsimp [z,HBMTranslatedHeckeEulerCenter.center];push_cast;ring
  have sep (u : ℂ) (ur : u∈roots f) : h≤‖z-u‖ := by
    let Y:=y+u.im
    let α:=(5/4:ℝ)+u.re
    let P':=(3+|Y|)^3
    have p' : 1≤P' := one_le_pow₀ (by linarith [abs_nonneg Y])
    have ui:=mem_inner ur
    have zero : f u=0 := (root_iff af fz ui).1 ur
    have point : center y+u=(α:ℂ)+I*Y := by apply Complex.ext <;> simp [HBMTranslatedHeckeEulerCenter.center,α,Y] <;> ring
    have ne : α<1-c/(1+Real.log P') := by
      by_contra! n
      apply free Q α Y n;change regularized deg Q (center y+u)=0 at zero;rwa [point] at zero
    have hg : 2*h≤c/(1+Real.log P') := hf.trans (div_le_div_of_nonneg_left cp.le
      (by linarith [Real.log_nonneg p']) (by gcongr;exact shift Q y ui))
    have re:=Complex.re_le_norm (z-u)
    rw [Complex.sub_re] at re
    change β-5/4-u.re≤_ at re
    dsimp only [α] at ne;change 1-h≤β at bl;linarith
  have est:=HBMTranslatedHeckeLandauExpansion.estimate af fz m1 hb sz hp sep
  have count:=total_le af fz m1 (fun w hw => hb w (sphere_subset_closedBall hw))
  have res:=est.trans (bd P _ _ p1 (Real.log_le_log vm vu) count)
  have da:=regular_at deg Q (center y+z) (by rw [cz];simp;change 1-h≤β at bl;linarith)
  have trans : logDeriv f z=logDeriv (regularized deg Q) (center y+z) := by
    change logDeriv ((regularized deg Q) ∘ (fun w : ℂ => center y+w)) z=_
    rw [logDeriv_comp da (by fun_prop),show deriv (fun w : ℂ => center y+w) z=1 from
      ((hasDerivAt_id z).const_add _).deriv,mul_one]
  rw [←cz,←trans];exact res

#print axioms uniform
end ThreeCubesResearch.HBMTranslatedHeckePrincipalContourBound
