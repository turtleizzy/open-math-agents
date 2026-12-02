import HBMTranslatedHeckePrimeHarmonicDetector

/-! Equality on actual Euler factors determines the imprimitive
multiplicative character on all nonzero integral ideals. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeAmplitudeExt
open NumberField HBMTranslatedIdealCounting HBMTranslatedHeckeUnitTwist
  HBMTranslatedHeckeWeight HBMTranslatedHeckePositivity
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

theorem ext (Q : Ideal (𝓞 K)) (ν μ : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
    (h : imprimitive Q ν=imprimitive Q μ) : amplitude Q ν=amplitude Q μ := by
  apply MonoidHom.ext;intro I
  obtain ⟨F,eq⟩:=HBMTranslatedHeckeSmoothExhaust.exists_factors I
  have same (P : HBMTranslatedHeckeEuler.PrimeIdeals K) : amplitude Q ν P.val=amplitude Q μ P.val:=congrFun h P
  rw [←eq,map_multiset_prod,map_multiset_prod,Multiset.map_map,Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl;intro P _;exact same P

#print axioms ext
end ThreeCubesResearch.HBMTranslatedHeckeAmplitudeExt
