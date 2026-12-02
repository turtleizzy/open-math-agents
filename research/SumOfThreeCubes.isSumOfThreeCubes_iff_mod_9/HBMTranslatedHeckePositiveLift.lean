import HBMTranslatedHeckeEvenLift

/-! One Hecke lift works simultaneously in every ideal class and for
both parities, with no varying sign on positive-norm generators. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePositiveLift
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting HBMTranslatedHeckeClass
  HBMTranslatedHeckeClassRatio HBMTranslatedHeckeResidueLift HBMTranslatedHeckeUnitTwist
  HBMTranslatedHeckeOdd HBMTranslatedHeckePhase HBMTranslatedHeckeCharacters HBMTranslatedHeckeEvenLift
  HBMTranslatedHeckeGeneratorOrbits HBMTranslatedHeckeOrbitMass HBMTranslatedHeckeAllRatios
  HBMTranslatedHeckeRamifiedScalars FractionalIdeal
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

def Realizes (Q : NZ K) (χ : MulChar ((𝓞 K)⧸Q.val) ℂ) (t : Fin (NumberField.Units.rank K)→ℝ)
    (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase) :=
  ∀ (J : NZ K) (α : idealSet K J) (ca : (represented K J α).val⊔Q.val=⊤),
    ∃ c : ℂ,‖c‖=1 ∧ ∀ (x : Nonzero J),0<Algebra.norm ℚ (x.val.val:K) →
      χ (scalar Q.val α ca x.val)/value (arch K t (fieldUnit J x))=c*idealValue Q.val ν (target J x).val

theorem exists_lift (Q : NZ K) (proper : Q.val≠⊤) (odd : Odd (Module.finrank ℚ K))
    (χ : MulChar ((𝓞 K)⧸Q.val) ℂ) :
    ∃ t : Fin (NumberField.Units.rank K)→ℝ,∃ ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase,
      (∀ i,0≤t i ∧ t i<1) ∧ Realizes Q χ t ν := by
  let : Finite ((𝓞 K)⧸Q.val) := finite_modulus Q
  obtain ⟨χK,t,ν,ht,_,spec⟩ := ideal_lift Q.val odd (asPhase χ)
  refine ⟨t,ν,ht,?_⟩
  intro J α ca
  let a := value (ν (FractionalIdeal.mk0 K (represented K J α)))
  let b := value (arch K t (genField α))
  let s := value (χK (parity K (genField α)))
  refine ⟨1/(a*b*s),by simp [a,b,s,value_norm],?_⟩
  intro x positive
  by_cases good : (target J x).val.val⊔Q.val=⊤
  · obtain ⟨r,d,eq,ev⟩ := ratio Q.val proper α ca x good
    have noSign : parity K (fieldUnit J x)=1 := if_pos positive
    have h := spec r d
    dsimp only at h
    rw [eq,←ideal_ratio,map_div (parity K),noSign,one_div,map_inv] at h
    have v := congrArg value h
    rw [map_div,value_div,value_div,value_div,value_inv,
      show value (asPhase χ (liftResidue Q.val r/liftResidue Q.val d))=
        χ (((liftResidue Q.val r/liftResidue Q.val d):((𝓞 K)⧸Q.val)ˣ):((𝓞 K)⧸Q.val)) from complex_value _ _,ev,
      map_div,value_div] at v
    rw [idealValue,if_pos good]
    dsimp only [a,b,s]
    field_simp [value_ne_zero] at v ⊢
    linear_combination -v
  · rw [omitted Q.val α ca χ x good,zero_div,idealValue,if_neg good,mul_zero]

#print axioms exists_lift
end ThreeCubesResearch.HBMTranslatedHeckePositiveLift
