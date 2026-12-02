import HBMTranslatedHeckeGeneratorOrbits

/-! Every integral ideal class has a regular base for every nonzero
proper ideal modulus, including when the auxiliary ideal has common
prime factors with the modulus. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeRegularBase
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedIdealCounting HBMTranslatedClassRepresentatives HBMTranslatedHeckeGeneratorOrbits
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

theorem exists_regular (J Q : NZ K) (proper : Q.val≠⊤) :
    ∃ α : idealSet K J,(represented K J α).val⊔Q.val=⊤ := by
  obtain ⟨a,eq⟩ := IsDedekindDomain.exists_sup_span_eq (Ideal.mul_le_left : J.val*Q.val≤J.val)
    (mul_ne_zero (nonZeroDivisors.coe_ne_zero J) (nonZeroDivisors.coe_ne_zero Q))
  have mem : a∈J.val := eq ▸ (show Ideal.span {a}≤J.val*Q.val⊔Ideal.span {a} from le_sup_right)
    (Ideal.subset_span (Set.mem_singleton _))
  have nz : a≠0 := by
    intro z
    rw [z,Ideal.span_singleton_zero,sup_bot_eq] at eq
    apply proper
    apply mul_left_cancel₀ (nonZeroDivisors.coe_ne_zero J)
    rwa [←Ideal.one_eq_top,mul_one]
  let x : Nonzero J := ⟨⟨a,mem⟩,nz⟩
  refine ⟨base J (target J x),?_⟩
  rw [base_repr]
  apply mul_left_cancel₀ (nonZeroDivisors.coe_ne_zero J)
  rw [Ideal.mul_sup,←Ideal.one_eq_top,mul_one,
    show J.val*(target J x).val.val=Ideal.span {a} from congrArg Subtype.val (generated J x),sup_comm]
  exact eq

#print axioms exists_regular
end ThreeCubesResearch.HBMTranslatedHeckeRegularBase
