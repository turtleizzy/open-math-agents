import HBMTranslatedHeckeFullLogWidth
import HBMTranslatedHeckeFullContourDisk
import HBMTranslatedHeckeContourBound
import HBMTranslatedHeckeContourDisk

/-! Quantitative control of the logarithmic derivative on the integration
line reaching a logarithmic distance to the left of Re(s)=1. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeFullContourBound
open HBMTranslatedHeckePositivity HBMTranslatedHeckeFullHarmonicContinuation NumberField NumberField.Units Complex Set Metric HBMTranslatedIdealCounting
  HBMTranslatedHeckeGlobalContinuation HBMTranslatedHeckeArbitraryLift
  HBMTranslatedHeckeSmoothIdealSaving HBMTranslatedHeckeUnitTwist
  HBMTranslatedHeckePolynomialWidth HBMTranslatedHeckeLandauFactor
  HBMTranslatedHeckeLandauEstimate HBMTranslatedHeckeLandauHorizontal HBMTranslatedHeckeEulerCenter
  HBMTranslatedHeckeContourDisk
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

theorem uniform (deg : Module.finrank ℚ K=3) :
    ∃ k C : ℝ,0<k ∧ 0<C ∧ ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ)
      (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
      (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν)
      (_ : imprimitive (modulus (K:=K) q).val (ν^2)≠imprimitive (modulus (K:=K) q).val 1) (y β : ℝ),
      let P:=parameter q t y
      1-k/(1+Real.log P)≤β → β≤1+1/32 →
      ‖logDeriv (continued (modulus (K:=K) q).val ν) ((β:ℂ)+I*y)‖≤C*(1+Real.log P)^2 := by
  obtain ⟨c,cp,free⟩ := HBMTranslatedHeckeFullLogWidth.zero_free deg
  obtain ⟨k,kp,sc⟩ := HBMTranslatedHeckeContourDisk.scale cp
  obtain ⟨A,a1,dat⟩ := HBMTranslatedHeckeFullContourDisk.data deg
  obtain ⟨C,cpos,bd⟩ := HBMTranslatedHeckeContourBound.budget a1 kp
  refine ⟨k,C,kp,cpos,?_⟩
  intro q inst ql χ t ν r nq y β P bl bh
  let Q:=(modulus (K:=K) q).val
  let f:=HBMTranslatedHeckeFullContourDisk.translated Q ν y
  let z:ℂ:=((β-5/4:ℝ):ℂ)
  let h:=k/(1+Real.log P)
  have nc:=HBMTranslatedHeckeFullLogWidth.first_nontrivial Q ν nq
  obtain ⟨M,m1,af,fz,hb,vm,vu⟩ := dat q ql χ t ν r nc y
  have p1 : 1≤P := parameter_pos ql t y
  obtain ⟨hp,hs,hf⟩ := sc P p1
  change 0<h at hp
  change h≤1/64 at hs
  change 2*h≤c/(1+Real.log (4*P)) at hf
  have sz : ‖z‖≤9/32 := by
    dsimp [z];rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    change 1-h≤β at bl;constructor <;> linarith
  have cz : center y+z=(β:ℂ)+I*y := by dsimp [z,HBMTranslatedHeckeEulerCenter.center];push_cast;ring
  have sep (u : ℂ) (ur : u∈roots f) : h≤‖z-u‖ := by
    let Y:=y+u.im
    let α:=(5/4:ℝ)+u.re
    let P':=parameter q t Y
    have p' : 1≤P' := parameter_pos ql t Y
    have ui := mem_inner ur
    have zero : f u=0 := (root_iff af fz ui).1 ur
    have point : center y+u=(α:ℂ)+I*Y := by
      apply Complex.ext <;> simp [HBMTranslatedHeckeEulerCenter.center,α,Y] <;> ring
    have ne : α<1-c/(1+Real.log P') := by
      by_contra! n
      apply free q ql χ t ν r nq α Y n
      change continued Q ν (center y+u)=0 at zero
      rwa [point] at zero
    have hg : 2*h≤c/(1+Real.log P') := hf.trans (div_le_div_of_nonneg_left cp.le
      (by linarith [Real.log_nonneg p']) (by gcongr;exact HBMTranslatedHeckeContourDisk.shift q t y ui))
    have re := Complex.re_le_norm (z-u)
    rw [Complex.sub_re] at re
    change β-5/4-u.re≤_ at re
    dsimp only [α] at ne
    change 1-h≤β at bl
    linarith
  have est := HBMTranslatedHeckeLandauExpansion.estimate af fz m1 hb sz hp sep
  have count := total_le af fz m1 (fun w hw => hb w (sphere_subset_closedBall hw))
  have res := est.trans (bd P _ _ p1 (Real.log_le_log vm vu) count)
  have da := HBMTranslatedHeckeFullHarmonicContinuation.holomorphic deg q ql χ t ν r nc (center y+z) (by
    rw [cz];simp;change 1-h≤β at bl;linarith)
  have trans : logDeriv f z=logDeriv (continued Q ν) (center y+z) := by
    change logDeriv ((continued Q ν) ∘ (fun w : ℂ => center y+w)) z=_
    rw [logDeriv_comp da (by fun_prop),show deriv (fun w : ℂ => center y+w) z=1 from
      ((hasDerivAt_id z).const_add _).deriv,mul_one]
  rw [←cz,←trans]
  exact res

#print axioms uniform
end ThreeCubesResearch.HBMTranslatedHeckeFullContourBound
