import HBMTranslatedHeckePrimeDivergence
import HBMTranslatedHeckeHigherDegrees

/-! Prime ideals with rational prime norms outside the kernel of any
nontrivial ordinary ideal-class character have divergent harmonic
sum. The conclusion therefore survives any fixed finite cutoff. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeDegreeOne
open NumberField Finset HBMTranslatedIdealCounting HBMTranslatedHeckeEuler
  HBMTranslatedHeckePhase HBMTranslatedHeckeUnitTwist HBMTranslatedHeckePrimeDivergence
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

def selected (χ : ClassGroup (𝓞 K)→*Phase) (P : PrimeIdeals K) : ℝ :=
  if (norm K P.val).Prime ∧ χ (ClassGroup.mk0 P.val)≠1 then (norm K P.val:ℝ)⁻¹ else 0

theorem divergent (χ : ClassGroup (𝓞 K)→*Phase) (hχ : χ≠1) : ¬Summable (selected χ) := by
  intro h
  let U := {P : PrimeIdeals K | ¬(norm K P.val).Prime}
  let f (P : PrimeIdeals K) : ℝ := (norm K P.val:ℝ)⁻¹
  have high : Summable (U.indicator f) := summable_subtype_iff_indicator.mp (HBMTranslatedHeckeHigherDegrees.summable K)
  apply HBMTranslatedHeckePrimeDivergence.divergent χ hχ
  refine (h.add high).of_nonneg_of_le (fun P => by unfold primeWeight;split <;> positivity) ?_
  intro P
  by_cases p : (norm K P.val).Prime <;> by_cases c : χ (ClassGroup.mk0 P.val)=1 <;>
    simp [selected,primeWeight,U,p,c,f]

theorem unbounded (χ : ClassGroup (𝓞 K)→*Phase) (hχ : χ≠1) (N : ℕ) :
    ∃ P : PrimeIdeals K, N<norm K P.val ∧ (norm K P.val).Prime ∧ χ (ClassGroup.mk0 P.val)≠1 := by
  by_contra! contra
  apply divergent χ hχ
  let V := (below K N).subtype (fun I => I.val.IsMaximal)
  apply summable_of_ne_finset_zero (s:=V)
  intro P out
  have pn : N<norm K P.val := by
    by_contra! pn;apply out;simpa [V] using ((mem_below P.val).2 pn)
  by_cases h : (norm K P.val).Prime
  · simp [selected,h,contra P pn h]
  · simp [selected,h]

#print axioms divergent
#print axioms unbounded
end ThreeCubesResearch.HBMTranslatedHeckeDegreeOne
