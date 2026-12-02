import HBMTranslatedHeckeSmoothedPerron
import HBMTranslatedHeckeTentInversion
import HBMTranslatedHeckeContourBound
import HBMTranslatedHeckePerronTail

/-! The tent-weighted sum over prime-ideal powers of a genuine Hecke
lift is its right-hand Perron integral, with a fixed normalization. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeTentPrimeSum
open Complex MeasureTheory Set Filter NumberField NumberField.Units
  HBMTranslatedIdealCounting HBMTranslatedHeckePositivity HBMTranslatedHeckeVonMangoldt
  HBMTranslatedHeckeSmoothedPerron HBMTranslatedHeckeTentMellin HBMTranslatedHeckeTentInversion
  HBMTranslatedHeckeUnitWindow HBMTranslatedHeckeTentCutoff HBMTranslatedHeckeGlobalContinuation
  HBMTranslatedHeckeUnitTwist
open scoped Classical nonZeroDivisors Topology
variable {K : Type*} [Field K] [NumberField K]

def primeSum (a : HBMTranslatedHeckeEuler.PrimeIdeals K→ℂ) (X : ℝ) :=
  ∑' v : Power K,coefficient a v*kernel (height v/X)
def integrand (L : ℂ→ℂ) (X : ℝ) (s : ℂ) := -logDeriv L s*((X:ℂ)^s*factor s)

theorem euler_derivative (deg : Module.finrank ℚ K=3) (Q : Ideal (𝓞 K))
    (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase) {s : ℂ} (hs : 1<s.re) :
    logDeriv (global Q ν) s=logDeriv (productValue (imprimitive Q ν)) s := by
  apply Filter.EventuallyEq.eq_of_nhds
  apply logDeriv_congr_nhds
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with w hw
  exact euler deg Q ν w hw

theorem perron (deg : Module.finrank ℚ K=3) (Q : Ideal (𝓞 K))
    (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase) {X σ : ℝ} (xp : 0<X) (sp : 1<σ) (sh : σ≤2) :
    primeSum (imprimitive Q ν) X=((1/(2*Real.pi):ℝ):ℂ)*∫ y : ℝ,integrand (global Q ν) X (line σ y) := by
  have p := prime_ideals (imprimitive Q ν) (omitted_norm Q ν) kernel xp sp
    (HBMTranslatedHeckeRadialDilation.kernel_converges _) (vertical (by linarith) sh)
    (fun x xp => Complex.continuous_ofReal.continuousAt.comp
      (tent_lip.continuous.continuousAt.comp (Real.continuousAt_log xp.ne')))
  rw [primeSum,p.tsum_eq]
  congr 1
  apply integral_congr_ae;filter_upwards with y
  have hs : 1<(line σ y).re := by simpa [line] using sp
  have nz : line σ y≠0 := by intro e;rw [e,Complex.zero_re] at hs;norm_num at hs
  rw [HBMTranslatedHeckeTentMellin.exact _ nz,integrand,euler_derivative deg Q ν hs]

theorem norm_bound (L : ℂ→ℂ) {X : ℝ} (xp : 0<X) {s : ℂ} (lo : 1/2 ≤ s.re) (hi : s.re≤2)
    {B : ℝ} (b : ‖logDeriv L s‖≤B) :
    ‖integrand L X s‖≤(B*X^s.re*cap)*HBMTranslatedHeckePerronTail.weight s.im := by
  unfold integrand;rw [norm_mul,norm_neg,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos xp]
  calc
    _ ≤ B*(X^s.re*(cap/(1+s.im^2))) := by
      exact mul_le_mul b (mul_le_mul_of_nonneg_left (factor_bound s lo hi) (Real.rpow_nonneg xp.le _))
        (by positivity) ((norm_nonneg _).trans b)
    _ = _ := by unfold HBMTranslatedHeckePerronTail.weight;ring

theorem differentiable {L : ℂ→ℂ} {X : ℝ} (xp : 0<X) {s : ℂ} (ah : AnalyticAt ℂ L s)
    (n : L s≠0) (s0 : s≠0) : DifferentiableAt ℂ (integrand L X) s := by
  have hd : DifferentiableAt ℂ (logDeriv L) s := ah.deriv.differentiableAt.div ah.differentiableAt n
  have fd : DifferentiableAt ℂ factor s := by unfold factor;fun_prop (disch := exact pow_ne_zero 2 s0)
  unfold integrand
  apply hd.neg.mul
  apply DifferentiableAt.mul _ fd
  exact differentiableAt_id.const_cpow (.inl (Complex.ofReal_ne_zero.2 xp.ne'))

#print axioms perron
#print axioms norm_bound
end ThreeCubesResearch.HBMTranslatedHeckeTentPrimeSum
