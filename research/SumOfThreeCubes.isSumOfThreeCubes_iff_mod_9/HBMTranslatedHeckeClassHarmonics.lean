import HBMTranslatedHeckeIntegerHarmonics

/-! Multiplying by any ordinary ideal-class character imposes the
remaining class Fourier phase without changing the generator criterion
or its frequency vector. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeClassHarmonics
open NumberField NumberField.Units HBMTranslatedIdealCounting HBMTranslatedHeckeGeneratorOrbits
  HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeEvenLift HBMTranslatedHeckePositiveLift
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

theorem twist (Q : NZ K) (χ : MulChar ((𝓞 K)⧸Q.val) ℂ) (t : Fin (rank K)→ℝ)
    (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase) (r : Realizes Q χ t ν)
    (η : ClassGroup (𝓞 K)→*Phase) : Realizes Q χ t (ν*(η.comp (ClassGroup.mk K))) := by
  intro J α ca
  obtain ⟨c,hc,eq⟩ := r J α ca
  let v := value (η ((ClassGroup.mk0 J)⁻¹))
  refine ⟨c/v,by simp [v,hc,value_norm],?_⟩
  intro x xp
  have cl : ClassGroup.mk0 (target J x).val=(ClassGroup.mk0 J)⁻¹ := (target J x).property
  have iv : idealValue Q.val (ν*(η.comp (ClassGroup.mk K))) (target J x).val=
      idealValue Q.val ν (target J x).val*v := by
    by_cases g : (target J x).val.val⊔Q.val=⊤
    · rw [idealValue,if_pos g,idealValue,if_pos g,MonoidHom.mul_apply,value_mul]
      rw [MonoidHom.comp_apply,ClassGroup.mk_mk0,cl]
    · simp [idealValue,g]
  rw [eq x xp,iv]
  have nz : v≠0 := value_ne_zero _
  field_simp

#print axioms twist
end ThreeCubesResearch.HBMTranslatedHeckeClassHarmonics
