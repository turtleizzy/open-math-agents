import HBMTranslatedHeckeArbitraryLift
import HBMTranslatedHeckeClassBoundary

/-! The 3-4-1 Euler inequality, the Dedekind real pole and the checked
continuations of a character and its square give true nonvanishing
everywhere on Re(s)=1 for twists of nonquadratic finite characters. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeLineNonvanishing
open NumberField NumberField.Units Complex Filter HBMTranslatedIdealCounting
  HBMTranslatedHeckeEvenLift HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeSmoothIdealSaving
  HBMTranslatedHeckeGlobalContinuation HBMTranslatedHeckeArbitraryLift HBMTranslatedHeckePositivity
  HBMTranslatedHeckePoleBound HBMTranslatedHeckeClassBoundary Asymptotics
open scoped Classical nonZeroDivisors Topology
variable {K : Type*} [Field K] [NumberField K]

theorem simple_slope (f : ℂ→ℂ) (a : ℂ) (hf : DifferentiableAt ℂ f (1+a)) (z : f (1+a)=0) :
    ∃ M : ℝ,∀ᶠ x : ℝ in 𝓝[>] 1, ‖f (x+a)‖/(x-1)≤M := by
  have path : Tendsto (fun x : ℝ => (x:ℂ)+a) (𝓝[>] 1) (𝓝 (1+a)) := by
    exact_mod_cast (Complex.continuous_ofReal.continuousAt.add_const a).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨M,hM⟩ := (hf.hasDerivAt.isBigO_sub.comp_tendsto path).exists_pos
  refine ⟨M,?_⟩
  filter_upwards [hM.2.bound,self_mem_nhdsWithin] with x h xg
  have x1 : 1<x := xg
  change ‖f ((x:ℂ)+a)-f (1+a)‖≤M*‖(x:ℂ)+a-(1+a)‖ at h
  rw [z,sub_zero,show (x:ℂ)+a-(1+a)=((x-1:ℝ):ℂ) by push_cast;ring,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)] at h
  exact (div_le_iff₀ (by linarith : 0<x-1)).2 h

theorem nonzero (deg : Module.finrank ℚ K=3) (q : ℕ) [NeZero q] (ql : 1<q)
    (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (nq : χ^2≠1)
    (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
    (r : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν) (y : ℝ) :
    global (modulus (K:=K) q).val ν (1+I*y)≠0 := by
  let Q := (modulus (K:=K) q).val
  let f := global Q ν
  let g := global Q (ν^2)
  have nc : χ≠1 := by intro h;apply nq;simp [h]
  have hf : DifferentiableAt ℂ f (1+I*y) := holomorphic deg q ql χ nc t ν r _ (by norm_num)
  have hg : DifferentiableAt ℂ g (1+2*I*y) :=
    holomorphic deg q ql (χ^2) nq _ (ν^2) (square (modulus q) χ t ν r) _ (by norm_num)
  let U (x : ℝ) := ‖productValue (imprimitive Q 1) x‖
  let L (x : ℝ) := ‖f (x+I*y)‖
  let T (x : ℝ) := ‖g (x+2*I*y)‖
  have pos (x : ℝ) (hx : 1<x) : 1≤U x^3*L x^4*T x := by
    have h := product_three Q ν hx y
    dsimp only [U,L,T,f,g]
    rw [euler deg Q ν _ (by simpa using hx),euler deg Q (ν^2) _ (by simpa using hx)]
    simpa only [norm_mul,norm_pow] using h
  have lim : Tendsto (fun x : ℝ => (x-1)*T x) (𝓝[>] 1) (𝓝 0) := by
    have p : Tendsto (fun x : ℝ => (x:ℂ)+2*I*y) (𝓝[>] 1) (𝓝 (1+2*I*y)) := by
      exact_mod_cast (Complex.continuous_ofReal.continuousAt.add_const (2*I*y)).tendsto.mono_left nhdsWithin_le_nhds
    have c := (hg.continuousAt.tendsto.comp p).norm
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

#print axioms nonzero
end ThreeCubesResearch.HBMTranslatedHeckeLineNonvanishing
