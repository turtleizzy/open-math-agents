import HBMTranslatedHeckePrincipalRight
import HBMTranslatedHeckePoleInversion

/-! Exact principal Perron identity after subtracting the simple pole contribution. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePrincipalPerron
open NumberField Complex Filter MeasureTheory HBMTranslatedIdealCounting HBMTranslatedHeckeSharpWeight
  HBMTranslatedHeckeGlobalContinuation HBMTranslatedHeckePositivity HBMTranslatedHeckePerronTest
  HBMTranslatedHeckeTentInversion HBMTranslatedHeckeSmoothedPerron HBMTranslatedHeckePrincipalOmittedContinuation
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

def pole (w X : ℝ) (s : ℂ) := (s-1)⁻¹*((X:ℂ)^s*factor w s)

theorem pole_integrable {w X σ : ℝ} (wp : 0<w) (w1 : w≤1) (xp : 0<X) (sp : 1<σ) (sh : σ≤2) :
    Integrable (fun y : ℝ => pole w X (line σ y)) := by
  let test:=HBMTranslatedHeckeSharpWeight.test w wp w1
  have re (y : ℝ) : (line σ y).re=σ := by simp [line]
  have ns (y : ℝ) : (line σ y)-1≠0 := sub_ne_zero.2 (fun e => by have r:=re y;rw [e,Complex.one_re] at r;linarith)
  have co : Continuous (fun y : ℝ => pole w X (line σ y)) := by
    apply continuous_iff_continuousAt.2;intro y
    have c : ContinuousAt (fun v : ℝ => line σ v) y := by unfold line;fun_prop
    have m:=((test.regular _ (by rw [re];linarith)).continuousAt.comp (f:=fun v : ℝ => line σ v) c)
    change ContinuousAt (fun v : ℝ => (line σ v-1)⁻¹*((X:ℂ)^line σ v*test.multiplier (line σ v))) y
    exact ((c.sub_const 1).inv₀ (ns y)).mul (((differentiableAt_id.const_cpow (.inl (Complex.ofReal_ne_zero.2 xp.ne'))).continuousAt.comp c).mul m)
  apply (integrable_inv_one_add_sq.const_mul ((σ-1)⁻¹*X^σ*cap)).mono' co.aestronglyMeasurable
  apply Eventually.of_forall;intro y
  have lo : σ-1≤‖line σ y-1‖ := by simpa [line] using Complex.re_le_norm (line σ y-1)
  have a:=inv_anti₀ (sub_pos.2 sp) lo
  have b:=test.decay (line σ y) (by rw [re];linarith) (by rw [re];exact sh)
  change ‖(line σ y-1)⁻¹*((X:ℂ)^(line σ y)*test.multiplier (line σ y))‖≤_
  rw [norm_mul,norm_inv,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos xp,re]
  apply (mul_le_mul a (mul_le_mul_of_nonneg_left b (Real.rpow_nonneg xp.le _)) (by positivity) (by positivity)).trans
  simp only [line,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_im,Complex.I_re,Complex.ofReal_re]
  ring_nf;apply le_rfl

theorem identity (deg : Module.finrank ℚ K=3) (Q : NZ K) {w X σ : ℝ}
    (wp : 0<w) (w1 : w≤1) (x1 : 1≤X) (sp : 1<σ) (sh : σ≤2) :
    let test:=HBMTranslatedHeckeSharpWeight.test w wp w1
    let L:=regularized deg Q
    Integrable (fun y : ℝ => HBMTranslatedHeckePerronTest.integral test L X (line σ y)) →
    primeSum test (imprimitive Q.val 1) X-((w*((1+w/2)*X-1):ℝ):ℂ)=
      ((1/(2*Real.pi):ℝ):ℂ)*(∫ y : ℝ,HBMTranslatedHeckePerronTest.integral test L X (line σ y)) := by
  intro test L ri
  have xp:=zero_lt_one.trans_le x1
  have eq (y : ℝ) : HBMTranslatedHeckePerronTest.integral test (global Q.val 1) X (line σ y)=
        HBMTranslatedHeckePerronTest.integral test L X (line σ y)+pole w X (line σ y) := by
    have sr : 1<(line σ y).re := by simpa [line] using sp
    unfold HBMTranslatedHeckePerronTest.integral pole
    rw [HBMTranslatedHeckeTentPrimeSum.euler_derivative deg Q.val 1 sr]
    change _= -logDeriv (regularized deg Q) (line σ y)*(_*factor w (line σ y))+_
    rw [HBMTranslatedHeckePrincipalRight.derivative deg Q sr,show test.multiplier=factor w by rfl]
    ring
  rw [perron test deg Q.val 1 xp sp sh,show (fun y : ℝ => HBMTranslatedHeckePerronTest.integral test (global Q.val 1) X (line σ y))=_ from funext eq,
    integral_add ri (pole_integrable wp w1 xp sp sh),mul_add,←HBMTranslatedHeckePoleInversion.inversion wp w1 x1 sp sh]
  unfold pole
  ring

#print axioms identity
end ThreeCubesResearch.HBMTranslatedHeckePrincipalPerron
