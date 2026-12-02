import HBMTranslatedHeckePrincipalPoleMellin
import HBMTranslatedHeckeGlobalContinuation
import HBMTranslatedHeckePrimeDivergence

/-! Meromorphic continuation, with the actual simple pole at one,
of the full Dedekind Euler product in every cubic field. The function
constructed here is the product of zeta and s-1. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeDedekindContinuation
open Complex NumberField MeasureTheory Filter Finset HBMTranslatedIdealCounting HBMTranslatedClassRepresentatives
  HBMTranslatedHeckeGlobalContinuation HBMTranslatedHeckeClassContinuation HBMTranslatedHeckeRadialContinuity
  HBMTranslatedHeckeTentMellin HBMTranslatedHeckePrincipalPoleMellin HBMTranslatedHeckePositivity
  HBMTranslatedHeckeEvenLift
open scoped Classical nonZeroDivisors Topology
variable {K : Type*} [Field K] [NumberField K]

def mass (deg : Module.finrank ℚ K=3) (J : NZ K) : ℂ :=
  (HBMTranslatedHeckePrincipalClassVolume.main (basis deg J).some).choose

def regularizedClass (deg : Module.finrank ℚ K=3) (J : NZ K) (s : ℂ) :=
  let M:=mass deg J
  ((s-1)*mellin (remainder (count J (fun _ => 1)) M) (-3*s)+M/3)/
    ((norm K J:ℂ)^(-s)*factor (-3*s))

theorem remainder_at (deg : Module.finrank ℚ K=3) (J : NZ K) (s : ℂ) (hs : s.re < -2) :
    MellinConvergent (remainder (count J (fun _ => 1)) (mass deg J)) s ∧
      DifferentiableAt ℂ (mellin (remainder (count J (fun _ => 1)) (mass deg J))) s := by
  obtain ⟨C,_,b⟩ := (HBMTranslatedHeckePrincipalClassVolume.main (basis deg J).some).choose_spec
  exact regular ((HBMTranslatedHeckeRadialContinuity.continuous J _).locallyIntegrableOn measurableSet_Ioi)
    (Real.exp_pos (-1)) (fun _ => at_zero J _) b s hs

private theorem denominator_regular (J : NZ K) (s : ℂ) (sp : 0<s.re) :
    DifferentiableAt ℂ (fun z : ℂ => (norm K J:ℂ)^(-z)*factor (-3*z)) s := by
  have n : (norm K J:ℂ)≠0 := Nat.cast_ne_zero.2 (positive J).ne'
  have sn (z : ℂ) (p : 0<z.re) : (-3*z)^2≠0 :=
    pow_ne_zero _ (mul_ne_zero (by norm_num) (by intro zs;rw [zs,Complex.zero_re] at p;linarith))
  apply DifferentiableAt.mul
  · exact differentiableAt_id.neg.const_cpow (.inl n)
  · unfold factor
    fun_prop (disch := exact sn s sp)

theorem class_regular (deg : Module.finrank ℚ K=3) (J : NZ K) (s : ℂ) (hs : 2/3<s.re) :
    DifferentiableAt ℂ (regularizedClass deg J) s := by
  let M:=mass deg J
  let F:=mellin (remainder (count J (fun _ => 1)) M)
  have r : DifferentiableAt ℂ F (-3*s) := (remainder_at deg J (-3*s) (by simp;linarith)).2
  have ds : DifferentiableAt ℂ (fun z : ℂ => -3*z) s := differentiableAt_id.const_mul _
  have d : DifferentiableAt ℂ (fun z => F (-3*z)) s := r.comp s ds
  have num : DifferentiableAt ℂ (fun z => (z-1)*F (-3*z)+M/3) s :=
    ((differentiableAt_id.sub_const 1).mul d).add_const _
  exact num.div (denominator_regular J s (by linarith)) (den_ne J (by linarith))

theorem class_agrees (deg : Module.finrank ℚ K=3) (J : NZ K) (s : ℂ) (hs : 1<s.re) :
    regularizedClass deg J s=(s-1)*continuation J (fun _ => 1) s := by
  have conv := (remainder_at deg J (-3*s) (by simp [Complex.neg_re,Complex.mul_re];linarith)).1
  have ev := add_back (count J (fun _ => 1)) (mass deg J) (-3*s) (by simp [Complex.neg_re,Complex.mul_re];linarith) conv
  unfold regularizedClass continuation
  rw [ev]
  rw [←mul_div_assoc]
  congr 1
  have sn : s-1≠0 := sub_ne_zero.2 (fun h => by rw [h] at hs;norm_num at hs)
  rw [show -3*s+3=(-3)*(s-1) by ring]
  field_simp [sn]<;>ring

def cleared (deg : Module.finrank ℚ K=3) (s : ℂ) := ∑ c : ClassGroup (𝓞 K),regularizedClass deg (anchor c) s

theorem regular_at (deg : Module.finrank ℚ K=3) (s : ℂ) (hs : 2/3<s.re) : DifferentiableAt ℂ (cleared deg) s :=
  DifferentiableAt.fun_sum (fun c _ => class_regular deg (anchor c) s hs)

theorem euler_agrees (deg : Module.finrank ℚ K=3) (s : ℂ) (hs : 1<s.re) :
    cleared deg s=(s-1)*productValue (imprimitive (⊤ : Ideal (𝓞 K)) 1) s := by
  rw [←euler deg _ _ _ hs,global,cleared,mul_sum]
  apply sum_congr rfl;intro c _
  rw [class_agrees deg _ _ hs]
  have eq : idealValue (⊤ : Ideal (𝓞 K)) 1=(fun _ => 1) := by
    funext I;simp [idealValue,value]
  rw [eq]

theorem pole (deg : Module.finrank ℚ K=3) : cleared deg 1=(dedekindZeta_residue K : ℂ) := by
  have lim := (regular_at deg 1 (by norm_num)).continuousAt.tendsto.comp
    (Complex.continuous_ofReal.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi (1:ℝ))))
  have eq : (fun x : ℝ => cleared deg (x:ℂ))=ᶠ[𝓝[>] (1:ℝ)] (fun x => ((x:ℂ)-1)*dedekindZeta K (x:ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [euler_agrees deg (x:ℂ) hx,HBMTranslatedHeckePrimeDivergence.principal hx]
  apply tendsto_nhds_unique _ (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
  simpa using lim.congr' eq

#print axioms regular_at
#print axioms euler_agrees
#print axioms pole
end ThreeCubesResearch.HBMTranslatedHeckeDedekindContinuation
