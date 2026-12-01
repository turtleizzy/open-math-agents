import GapPrimeSieveGrowth
import LongHistory

namespace A399669
open Filter Real Topology

/-- The full leading constant is preserved throughout every sublogarithmic history. -/
theorem sublogarithmic_mean (m a B : ℕ) (hm : 0 < m) (H : ℕ → ℕ)
    (hH : Tendsto (fun X : ℕ => (H X:ℝ)/log X) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (previousMass (H X) m a B X:ℝ)*(log X/X)^2) atTop (𝓝 (meanCoefficient m a)) :=
  growing_mean_of_shift_bound averageShiftBound m a B hm H hH

/-- The logarithm separates histories preserving the full global leading
coefficient 2 from histories leaving a zero leading coefficient. -/
theorem global_history_scale (H : ℕ → ℕ) :
    (Tendsto (fun X : ℕ => (H X:ℝ)/log X) atTop (𝓝 0) →
       Tendsto (fun X : ℕ => (previousMass (H X) 1 0 0 X:ℝ)*(log X/X)^2) atTop (𝓝 2)) ∧
    (Tendsto (fun X : ℕ => log X/((H X:ℝ)+1)) atTop (𝓝 0) →
       Tendsto (fun X : ℕ => (previousMass (H X) 1 0 0 X:ℝ)*(log X/X)^2) atTop (𝓝 0)) := by
  refine ⟨fun h => ?_,superlogarithmic_mean_zero 1 0 0 H⟩
  simpa only [meanCoefficient_one] using sublogarithmic_mean 1 0 0 (by decide) H h

end A399669
#print axioms A399669.sublogarithmic_mean
#print axioms A399669.global_history_scale
