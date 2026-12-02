import HBMTranslatedClassRepresentatives
import HBMTranslatedPrimitiveTriples

/-! In an arbitrary integral ideal class of a cubic number field, an ideal
is divisible by the principal ideal (h) exactly when h divides all three
coordinates of its fundamental-cone representative in the fixed ideal lattice. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedClassCoordinates
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting HBMTranslatedPrimitiveTriples
open scoped nonZeroDivisors
variable (K : Type*) [Field K] [NumberField K] (J : NZ K)

def chart (degree : Module.finrank ℚ K=3) : J.val ≃ₗ[ℤ] Vec := by
  let eq : Module.finrank ℤ J.val=Module.finrank ℤ (𝓞 K) :=
    Ideal.finrank_eq_finrank (Module.Free.chooseBasis ℤ (𝓞 K)) J.val (nonZeroDivisors.coe_ne_zero J)
  apply Classical.choice (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq ?_)
  rw [eq,RingOfIntegers.rank,degree]
  simp [Vec]

variable {K J}
theorem divisor_iff (e : J.val ≃ₗ[ℤ] Vec) (a : idealSet K J) (h : ℕ) :
    Ideal.span {(h:𝓞 K)} ∣ (represented K J a).val ↔ h∣content (e (generator K J a)) := by
  have j0 := nonZeroDivisors.coe_ne_zero J
  have transform : Ideal.span {(h:𝓞 K)} ∣ (represented K J a).val ↔
      ∃ t : J.val,(h:ℤ) • t=generator K J a := by
    rw [←mul_dvd_mul_iff_left j0,represented_generator,Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem,
      mul_comm J.val,Ideal.mem_span_singleton_mul]
    constructor
    · rintro ⟨t,ht,eq⟩
      refine ⟨⟨t,ht⟩,Subtype.ext ?_⟩
      simpa [zsmul_eq_mul] using eq
    · rintro ⟨t,eq⟩
      refine ⟨t.val,t.property,?_⟩
      simpa [zsmul_eq_mul] using congrArg Subtype.val eq
  rw [transform,dvd_iff]
  constructor
  · rintro ⟨t,eq⟩ i
    rw [←eq,map_smul]
    exact ⟨e t i,rfl⟩
  · intro div
    choose f hf using div
    refine ⟨e.symm f,e.injective ?_⟩
    rw [map_smul,e.apply_symm_apply]
    funext i
    exact (hf i).symm

theorem coordinates_nonzero (e : J.val ≃ₗ[ℤ] Vec) (a : idealSet K J) :
    e (generator K J a)≠0 := by
  intro zero
  have ga : (generator K J a).val=0 := congrArg Subtype.val (e.map_eq_zero_iff.1 zero)
  have id := represented_generator K J a
  rw [ga,Ideal.span_singleton_zero] at id
  exact (mul_ne_zero (nonZeroDivisors.coe_ne_zero J) (nonZeroDivisors.coe_ne_zero _)) id

#print axioms chart
#print axioms divisor_iff
end ThreeCubesResearch.HBMTranslatedClassCoordinates
