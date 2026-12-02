import HBMTranslatedHeckeIdealSublattice
import HBMTranslatedHeckePeriodicSublattice

/-! Coordinate transport of the divisibility sublattice. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeTransportLattice
open NumberField HBMTranslatedIdealCounting HBMTranslatedPrimitiveTriples
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

def inside (e : J.val≃ₗ[ℤ]Vec) (A : NZ K) : AddSubgroup Vec :=
  ((J.val*A.val).toAddSubgroup.addSubgroupOf J.val.toAddSubgroup).map e.toAddMonoidHom

theorem index (e : J.val≃ₗ[ℤ]Vec) (A : NZ K) : (inside e A).index=norm K A := by
  rw [inside,AddSubgroup.index_map_of_bijective e.bijective]
  exact HBMTranslatedHeckeIdealSublattice.index J A

theorem mem (e : J.val≃ₗ[ℤ]Vec) (A : NZ K) (x : J.val) : e x∈inside e A ↔ x.val∈J.val*A.val := by
  constructor
  · rintro ⟨v,h,eq⟩;exact e.injective eq ▸ h
  · exact fun h => ⟨x,h,rfl⟩

#print axioms index
#print axioms mem
end ThreeCubesResearch.HBMTranslatedHeckeTransportLattice
