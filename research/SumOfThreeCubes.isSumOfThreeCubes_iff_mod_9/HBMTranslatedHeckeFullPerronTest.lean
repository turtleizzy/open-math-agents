import HBMTranslatedHeckePerronTest
import HBMTranslatedHeckeFullHarmonicContinuation

/-! Right-line Perron evaluation for the globally continued Euler product. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeFullPerronTest
open NumberField Complex Filter MeasureTheory HBMTranslatedIdealCounting
  HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeFullHarmonicContinuation HBMTranslatedHeckePositivity
  HBMTranslatedHeckePerronTest HBMTranslatedHeckeSmoothedPerron
open scoped nonZeroDivisors Classical Topology
variable {K : Type*} [Field K] [NumberField K]

theorem derivative (deg : Module.finrank ℚ K=3) (Q : Ideal (𝓞 K)) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
    {s : ℂ} (sp : 1<s.re) : logDeriv (continued Q ν) s=logDeriv (productValue (imprimitive Q ν)) s := by
  apply Filter.EventuallyEq.eq_of_nhds
  apply logDeriv_congr_nhds
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds sp] with w hw
  exact agrees deg Q ν w hw

theorem perron (test : Test) (deg : Module.finrank ℚ K=3) (Q : Ideal (𝓞 K))
    (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase) {X σ : ℝ} (xp : 0<X) (sp : 1<σ) (sh : σ≤2) :
    primeSum test (imprimitive Q ν) X=((1/(2*Real.pi):ℝ):ℂ)*∫ y : ℝ,integral test (continued Q ν) X (line σ y) := by
  rw [HBMTranslatedHeckePerronTest.perron test deg Q ν xp sp sh];congr 1
  apply integral_congr_ae;filter_upwards with y
  have hs : 1<(line σ y).re := by simpa [line] using sp
  unfold HBMTranslatedHeckePerronTest.integral
  rw [HBMTranslatedHeckeTentPrimeSum.euler_derivative deg Q ν hs,derivative deg Q ν hs]

#print axioms perron
end ThreeCubesResearch.HBMTranslatedHeckeFullPerronTest
