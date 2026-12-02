import HBMTranslatedHeckeAllRatios

/-! The residue character vanishes on exactly the ideal Euler factors
omitted by the modulus, independently of the generator and auxiliary ideal. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeRamifiedScalars
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting HBMTranslatedHeckeClass
  HBMTranslatedHeckeClassRatio HBMTranslatedHeckeGeneratorOrbits
open scoped Classical nonZeroDivisors

theorem span_of_unit {R : Type*} [CommRing R] (Q : Ideal R) (a : R)
    (un : IsUnit (Ideal.Quotient.mk Q a)) : Ideal.span {a}⊔Q=⊤ := by
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.1 un
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective b
  have mem : 1-a*v∈Q := (Ideal.Quotient.eq_zero_iff_mem).1 (by rw [map_sub,map_one,map_mul,hb,sub_self])
  apply (Ideal.eq_top_iff_one _).2
  have first : a*v∈Ideal.span {a} := Ideal.mem_span_singleton.2 ⟨v,rfl⟩
  exact Submodule.mem_sup.2 ⟨a*v,first,1-a*v,mem,by ring⟩

variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

theorem regular_iff (Q : Ideal (𝓞 K)) (α : idealSet K J) (ca : (represented K J α).val⊔Q=⊤)
    (x : Nonzero J) : IsUnit (scalar Q α ca x.val) ↔ (target J x).val.val⊔Q=⊤ := by
  obtain ⟨a,ha,p⟩ := scalar_spec Q α ca x.val
  have eq : (target J x).val.val⊔Q=Ideal.span {a}*(represented K J α).val⊔Q := by
    apply mul_left_cancel₀ (nonZeroDivisors.coe_ne_zero J)
    rw [Ideal.mul_sup,Ideal.mul_sup,
      show J.val*(target J x).val.val=Ideal.span {x.val.val} from congrArg Subtype.val (generated J x),
      mul_left_comm J.val (Ideal.span {a}),represented_generator,Ideal.span_singleton_mul_span_singleton]
    exact residue_span _ p
  rw [eq,Ideal.mul_sup_eq_of_coprime_right ca,←ha]
  exact ⟨span_of_unit Q a,unit_of_span Q a⟩

theorem omitted (Q : Ideal (𝓞 K)) (α : idealSet K J) (ca : (represented K J α).val⊔Q=⊤)
    (χ : MulChar ((𝓞 K)⧸Q) ℂ) (x : Nonzero J) (bad : (target J x).val.val⊔Q≠⊤) :
    χ (scalar Q α ca x.val)=0 := MulChar.map_nonunit χ (mt (regular_iff Q α ca x).1 bad)

#print axioms omitted
end ThreeCubesResearch.HBMTranslatedHeckeRamifiedScalars
