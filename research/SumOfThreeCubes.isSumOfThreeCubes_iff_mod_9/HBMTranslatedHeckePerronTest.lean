import HBMTranslatedHeckeTentPrimeSum

/-! A common class of Mellin weights with quadratic decay on the
integration lines. All test constants are independent of the field and
the test, allowing shrinking cutoff intervals. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePerronTest
open Complex NumberField MeasureTheory Set Filter HBMTranslatedIdealCounting
  HBMTranslatedHeckePositivity HBMTranslatedHeckeVonMangoldt HBMTranslatedHeckeSmoothedPerron
  HBMTranslatedHeckeTentInversion HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeGlobalContinuation
open scoped Classical nonZeroDivisors Topology

structure Test where
  weight : ℝ→ℂ
  multiplier : ℂ→ℂ
  continuous_pos : ∀ x : ℝ,0<x → ContinuousAt weight x
  converges : ∀ s : ℂ,0<s.re → MellinConvergent weight s
  exact_mellin : ∀ s : ℂ,0<s.re → mellin weight s=multiplier s
  regular : ∀ s : ℂ,0<s.re → DifferentiableAt ℂ multiplier s
  decay : ∀ s : ℂ,1/2 ≤ s.re → s.re≤2 → ‖multiplier s‖≤cap/(1+s.im^2)

variable {K : Type*} [Field K] [NumberField K]

def integral (test : Test) (L : ℂ→ℂ) (X : ℝ) (s : ℂ) :=
  -logDeriv L s*((X:ℂ)^s*test.multiplier s)
def primeSum (test : Test) (a : HBMTranslatedHeckeEuler.PrimeIdeals K→ℂ) (X : ℝ) :=
  ∑' v : Power K,coefficient a v*test.weight (height v/X)

theorem vertical (test : Test) {σ : ℝ} (lo : 1/2≤σ) (hi : σ≤2) : VerticalIntegrable (mellin test.weight) σ := by
  let z (y : ℝ) : ℂ:=σ+y*I
  have re (y : ℝ) : (z y).re=σ := by simp [z]
  have sp (y : ℝ) : 0<(z y).re := by rw [re];linarith
  have cont : Continuous (fun y => test.multiplier (z y)) := by
    apply continuous_iff_continuousAt.2;intro y
    exact (test.regular (z y) (sp y)).continuousAt.comp (f:=z) (x:=y) (by dsimp [z];fun_prop)
  have int : Integrable (fun y => test.multiplier (z y)) := by
    apply (integrable_inv_one_add_sq.const_mul cap).mono' cont.aestronglyMeasurable
    exact Eventually.of_forall (fun y => by simpa [z,div_eq_mul_inv] using test.decay (z y) (re y ▸ lo) (re y ▸ hi))
  exact int.congr (Eventually.of_forall (fun y => (test.exact_mellin (z y) (sp y)).symm))

theorem perron (test : Test) (deg : Module.finrank ℚ K=3) (Q : Ideal (𝓞 K))
    (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase) {X σ : ℝ} (xp : 0<X) (sp : 1<σ) (sh : σ≤2) :
    primeSum test (imprimitive Q ν) X=((1/(2*Real.pi):ℝ):ℂ)*∫ y : ℝ,integral test (global Q ν) X (line σ y) := by
  have p := prime_ideals (imprimitive Q ν) (omitted_norm Q ν) test.weight xp sp
    (test.converges _ (by simpa using (zero_lt_one.trans sp))) (vertical test (by linarith) sh) test.continuous_pos
  rw [primeSum,p.tsum_eq];congr 1
  apply integral_congr_ae;filter_upwards with y
  have hs : 1<(line σ y).re := by simpa [line] using sp
  rw [test.exact_mellin _ (zero_lt_one.trans hs),integral,HBMTranslatedHeckeTentPrimeSum.euler_derivative deg Q ν hs]

theorem norm_bound (test : Test) (L : ℂ→ℂ) {X : ℝ} (xp : 0<X) {s : ℂ} (lo : 1/2 ≤ s.re) (hi : s.re≤2)
    {B : ℝ} (b : ‖logDeriv L s‖≤B) :
    ‖integral test L X s‖≤(B*X^s.re*cap)*HBMTranslatedHeckePerronTail.weight s.im := by
  unfold integral;rw [norm_mul,norm_neg,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos xp]
  calc
    _ ≤ B*(X^s.re*(cap/(1+s.im^2))) := mul_le_mul b (mul_le_mul_of_nonneg_left (test.decay s lo hi)
      (Real.rpow_nonneg xp.le _)) (by positivity) ((norm_nonneg _).trans b)
    _ = _ := by unfold HBMTranslatedHeckePerronTail.weight;ring

theorem differentiable (test : Test) {L : ℂ→ℂ} {X : ℝ} (xp : 0<X) {s : ℂ} (ah : AnalyticAt ℂ L s)
    (n : L s≠0) (s0 : 0<s.re) : DifferentiableAt ℂ (integral test L X) s := by
  have hd : DifferentiableAt ℂ (logDeriv L) s := ah.deriv.differentiableAt.div ah.differentiableAt n
  unfold integral
  exact hd.neg.mul ((differentiableAt_id.const_cpow (.inl (Complex.ofReal_ne_zero.2 xp.ne'))).mul (test.regular s s0))

#print axioms perron
#print axioms differentiable
end ThreeCubesResearch.HBMTranslatedHeckePerronTest
