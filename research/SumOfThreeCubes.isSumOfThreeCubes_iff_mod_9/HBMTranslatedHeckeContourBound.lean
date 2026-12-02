import HBMTranslatedHeckeContourDisk

/-! Quantitative control of the logarithmic derivative on the integration
line reaching a logarithmic distance to the left of Re(s)=1. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeContourBound
open NumberField NumberField.Units Complex Set Metric HBMTranslatedIdealCounting
  HBMTranslatedHeckeGlobalContinuation HBMTranslatedHeckeArbitraryLift
  HBMTranslatedHeckeSmoothIdealSaving HBMTranslatedHeckeUnitTwist
  HBMTranslatedHeckePolynomialWidth HBMTranslatedHeckeLandauFactor
  HBMTranslatedHeckeLandauEstimate HBMTranslatedHeckeLandauHorizontal HBMTranslatedHeckeEulerCenter
  HBMTranslatedHeckeContourDisk
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

theorem budget {A k : ℝ} (a1 : 1≤A) (kp : 0<k) : ∃ C : ℝ,0<C ∧
    ∀ (P V N : ℝ),1≤P → V≤Real.log (A*P) → N≤V/Real.log (4/3) →
    N/(k/(1+Real.log P))+704*(1+V+N*Real.log 8)≤C*(1+Real.log P)^2 := by
  let a:=1+Real.log A
  let D:=a/Real.log (4/3)
  have ap : 0<a := by dsimp [a];linarith [Real.log_nonneg a1]
  have ln : 0<Real.log (4/3) := Real.log_pos (by norm_num)
  have dp : 0<D := div_pos ap ln
  have l8 : 0≤Real.log 8 := Real.log_nonneg (by norm_num)
  refine ⟨D/k+704*(1+a+D*Real.log 8),by positivity,?_⟩
  intro P V N p1 vu nu
  let l:=1+Real.log P
  have l1 : 1≤l := by dsimp [l];linarith [Real.log_nonneg p1]
  have lp : 0<l := zero_lt_one.trans_le l1
  have vl : V≤a*l := by
    rw [Real.log_mul (zero_lt_one.trans_le a1).ne' (zero_lt_one.trans_le p1).ne'] at vu
    dsimp [a,l];nlinarith [mul_nonneg (Real.log_nonneg a1) (Real.log_nonneg p1)]
  have nl : N≤D*l := nu.trans (by dsimp [D];rw [div_mul_eq_mul_div];gcongr)
  change N/(k/l)+704*(1+V+N*Real.log 8)≤_*l^2
  have e : N/(k/l)≤(D/k)*l^2 := by
    rw [div_div_eq_mul_div];apply (div_le_iff₀ kp).2
    calc
      N*l ≤ D*l*l := mul_le_mul_of_nonneg_right nl lp.le
      _ = _ := by field_simp
  have f : 1+V+N*Real.log 8≤(1+a+D*Real.log 8)*l^2 := by
    have h := mul_le_mul_of_nonneg_right nl l8
    have h' : 1+V+N*Real.log 8≤(1+a+D*Real.log 8)*l := by nlinarith
    exact h'.trans (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg lp.le (sub_nonneg.2 l1)]) (by positivity))
  nlinarith

theorem uniform (deg : Module.finrank ℚ K=3) :
    ∃ k C : ℝ,0<k ∧ 0<C ∧ ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (_ : χ^2≠1)
      (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
      (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν) (y β : ℝ),
      let P:=parameter q t y
      1-k/(1+Real.log P)≤β → β≤1+1/32 →
      ‖logDeriv (global (modulus (K:=K) q).val ν) ((β:ℂ)+I*y)‖≤C*(1+Real.log P)^2 := by
  obtain ⟨c,cp,free⟩ := HBMTranslatedHeckeLogWidth.zero_free deg
  obtain ⟨k,kp,sc⟩ := HBMTranslatedHeckeContourDisk.scale cp
  obtain ⟨A,a1,dat⟩ := data deg
  obtain ⟨C,cpos,bd⟩ := budget a1 kp
  refine ⟨k,C,kp,cpos,?_⟩
  intro q inst ql χ nq t ν r y β P bl bh
  let Q:=(modulus (K:=K) q).val
  let f:=translated Q ν y
  let z:ℂ:=((β-5/4:ℝ):ℂ)
  let h:=k/(1+Real.log P)
  have nc : χ≠1 := by intro e;apply nq;simp [e]
  obtain ⟨M,m1,af,fz,hb,vm,vu⟩ := dat q ql χ nc t ν r y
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
      apply free q ql χ nq t ν r α Y n
      change global Q ν (center y+u)=0 at zero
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
  have da := holomorphic deg q ql χ nc t ν r (center y+z) (by
    rw [cz];simp;change 1-h≤β at bl;linarith)
  have trans : logDeriv f z=logDeriv (global Q ν) (center y+z) := by
    change logDeriv ((global Q ν) ∘ (fun w : ℂ => center y+w)) z=_
    rw [logDeriv_comp da (by fun_prop),show deriv (fun w : ℂ => center y+w) z=1 from
      ((hasDerivAt_id z).const_add _).deriv,mul_one]
  rw [←cz,←trans]
  exact res

#print axioms budget
#print axioms uniform
end ThreeCubesResearch.HBMTranslatedHeckeContourBound
