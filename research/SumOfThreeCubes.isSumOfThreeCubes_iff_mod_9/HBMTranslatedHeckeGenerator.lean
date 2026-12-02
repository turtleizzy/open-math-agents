import HBMTranslatedHeckePhase
import HBMTranslatedHeckeClassRatio

/-! The actual finite residue character in the class sum (7.1) becomes
a genuine character of fractional ideals with an explicit archimedean
correction. This works in every ideal class, with no coprimality
condition on its auxiliary ideal. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeGenerator
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting HBMTranslatedHeckeClass
  HBMTranslatedHeckeCharacters HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeOdd
  HBMTranslatedHeckeResidueLift HBMTranslatedHeckeClassRatio HBMTranslatedHeckePhase
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

theorem lift_character (Q : NZ K) (proper : Q.val≠⊤) (odd : Odd (Module.finrank ℚ K))
    (χ : MulChar ((𝓞 K)⧸Q.val) ℂ) :
    ∃ χK : Kˣ→*Phase,∃ t : Fin (NumberField.Units.rank K)→ℝ,
    ∃ ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase,
    (∀ i,0≤t i ∧ t i<1) ∧ ∀ (α β : idealSet K J) (ca : (represented K J α).val⊔Q.val=⊤)
      (_cb : (represented K J β).val⊔Q.val=⊤),let x:=genField β/genField α
      χ (scalar Q.val α ca (generator K J β)) =
      ((unitCircle (ν (FractionalIdeal.mk0 K (represented K J β)/FractionalIdeal.mk0 K (represented K J α))*
        χK (parity K x)*arch K t x):Circle):ℂ) := by
  let : Finite ((𝓞 K)⧸Q.val) := finite_modulus Q
  obtain ⟨χK,t,ν,tb,_,spec⟩ := ideal_lift Q.val odd (asPhase χ)
  refine ⟨χK,t,ν,tb,fun α β ca cb => ?_⟩
  dsimp only
  obtain ⟨a,b,rat,res⟩ := regular_ratio Q.val proper α β ca cb
  have ev := spec a b
  dsimp only at ev
  rw [rat,←quotient] at ev
  rw [←res,←complex_value,ev]
  congr 2
  rw [mul_right_comm _ (χK _) (arch K t _),div_mul_cancel,div_mul_cancel]

#print axioms lift_character
end ThreeCubesResearch.HBMTranslatedHeckeGenerator
