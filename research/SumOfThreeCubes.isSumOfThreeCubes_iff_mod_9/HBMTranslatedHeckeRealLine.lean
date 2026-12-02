import HBMTranslatedHeckePrincipalOmittedContinuation
import HBMTranslatedHeckeLineNonvanishing

/-! Nonvanishing on the entire line Re(s)=1 for principal ideal
characters, and off its real point for all compatible real characters
having nonprincipal finite part. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeRealLine
open NumberField NumberField.Units Complex Filter HBMTranslatedIdealCounting HBMTranslatedHeckePositivity
  HBMTranslatedHeckePoleBound HBMTranslatedHeckeClassBoundary HBMTranslatedHeckeUnitTwist
  HBMTranslatedHeckeLineNonvanishing HBMTranslatedHeckeGlobalContinuation HBMTranslatedHeckeSmoothIdealSaving
  HBMTranslatedHeckePrincipalOmittedContinuation HBMTranslatedHeckeDedekindContinuation
open scoped Classical nonZeroDivisors Topology
variable {K : Type*} [Field K] [NumberField K]

def principal (deg : Module.finrank ℚ K=3) (Q : NZ K) (s : ℂ) := regularized deg Q s/(s-1)

theorem principal_euler (deg : Module.finrank ℚ K=3) (Q : NZ K) {s : ℂ} (sp : 1<s.re) :
    principal deg Q s=productValue (imprimitive Q.val 1) s := by
  rw [principal,agrees deg Q s sp,mul_div_cancel_left₀ _ (sub_ne_zero.2 (fun h => by rw [h] at sp;norm_num at sp))]

theorem principal_regular (deg : Module.finrank ℚ K=3) (Q : NZ K) (s : ℂ) (sp : 2/3<s.re) (sn : s≠1) :
    DifferentiableAt ℂ (principal deg Q) s := (HBMTranslatedHeckePrincipalOmittedContinuation.regular_at deg Q s sp).div
      (differentiableAt_id.sub_const 1) (sub_ne_zero.2 sn)

theorem criterion (Q : Ideal (𝓞 K)) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
    (f g : ℂ→ℂ) (y : ℝ) (hf : DifferentiableAt ℂ f (1+I*y)) (hg : ContinuousAt g (1+2*I*y))
    (fa : ∀ s : ℂ,1<s.re → f s=productValue (imprimitive Q ν) s)
    (ga : ∀ s : ℂ,1<s.re → g s=productValue (imprimitive Q (ν^2)) s) : f (1+I*y)≠0 := by
  let U (x : ℝ) := ‖productValue (imprimitive Q 1) x‖
  let L (x : ℝ) := ‖f (x+I*y)‖
  let T (x : ℝ) := ‖g (x+2*I*y)‖
  have pos (x : ℝ) (hx : 1<x) : 1≤U x^3*L x^4*T x := by
    have h := product_three Q ν hx y
    dsimp only [U,L,T]
    rw [fa _ (by simpa using hx),ga _ (by simpa using hx)]
    simpa only [norm_mul,norm_pow] using h
  have lim : Tendsto (fun x : ℝ => (x-1)*T x) (𝓝[>] 1) (𝓝 0) := by
    have p : Tendsto (fun x : ℝ => (x:ℂ)+2*I*y) (𝓝[>] 1) (𝓝 (1+2*I*y)) := by
      exact_mod_cast (Complex.continuous_ofReal.continuousAt.add_const (2*I*y)).tendsto.mono_left nhdsWithin_le_nhds
    have c := (hg.tendsto.comp p).norm
    have v : Tendsto (fun x : ℝ => x-1) (𝓝[>] 1) (𝓝 0) := by
      simpa using ((continuousAt_id (x:=(1:ℝ))).sub_const 1).mono_left nhdsWithin_le_nhds
    simpa only [zero_mul,Function.comp_def,T] using v.mul c
  let C := dedekindZeta_residue K+1
  have maj : dedekindZeta_residue K<C := by dsimp [C];linarith
  have ub : ∀ᶠ x : ℝ in 𝓝[>] 1,(x-1)*U x≤C := by
    filter_upwards [residue_majorant K maj] with x h
    exact h _ (omitted_norm Q 1) (x:ℂ) rfl
  have growth := ratio_bound (L:=L) (U:=U) (T:=T) (fun _ => ⟨norm_nonneg _,norm_nonneg _,norm_nonneg _⟩)
    pos ((dedekindZeta_residue_pos K).trans maj) ub lim
  intro z
  obtain ⟨M,b⟩ := simple_slope f (I*y) hf z
  obtain ⟨x,gx,bx⟩ := ((growth.eventually_gt_atTop M).and b).exists
  exact (not_lt_of_ge bx) gx

theorem shifted {y : ℝ} (yn : y≠0) : (1+I*y:ℂ)≠1 ∧ (1+2*I*y:ℂ)≠1 := by
  constructor <;> intro h <;> have e:=congrArg Complex.im h <;> simp at e <;> exact yn e

theorem principal_line (deg : Module.finrank ℚ K=3) (Q : NZ K) (y : ℝ) : regularized deg Q (1+I*y)≠0 := by
  by_cases yz : y=0
  · simp only [yz,Complex.ofReal_zero,mul_zero,add_zero,regularized,pole]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (dedekindZeta_residue_ne_zero K)) (removed_ne Q (by norm_num))
  obtain ⟨h1,h2⟩:=shifted yz
  have v:=criterion Q.val 1 (principal deg Q) (principal deg Q) y
    (principal_regular deg Q _ (by norm_num) h1) (principal_regular deg Q _ (by norm_num) h2).continuousAt
    (fun _ => principal_euler deg Q) (by simp only [one_pow];exact fun _ => principal_euler deg Q)
  exact fun h => v (by rw [principal,h,zero_div])

theorem real_off_axis (deg : Module.finrank ℚ K=3) (q : ℕ) [NeZero q] (ql : 1<q)
    (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (cn : χ≠1)
    (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase) (real : ν^2=1)
    (r : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν) (y : ℝ) (yn : y≠0) :
    global (modulus (K:=K) q).val ν (1+I*y)≠0 := by
  let Q:=modulus (K:=K) q
  apply criterion Q.val ν (global Q.val ν) (principal deg Q) y
    (HBMTranslatedHeckeArbitraryLift.holomorphic deg q ql χ cn t ν r _ (by norm_num))
    (principal_regular deg Q _ (by norm_num) (shifted yn).2).continuousAt (euler deg Q.val ν)
  intro s sp;rw [real,principal_euler deg Q sp]

#print axioms principal_line
#print axioms real_off_axis
end ThreeCubesResearch.HBMTranslatedHeckeRealLine
