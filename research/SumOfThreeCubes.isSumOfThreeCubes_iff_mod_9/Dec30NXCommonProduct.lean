import Dec30NXCommonRaise

/-! The common product and the product omitting one factor. -/

namespace ThreeCubesResearch.NX
open EisensteinResidual QuadraticAlgebra FX.FixedOne Solid

set_option maxHeartbeats 2000000

namespace Common

set_option linter.unusedSectionVars false
variable {ι : Type*}
variable [Fintype ι] [DecidableEq ι]

def whole (U : ι → Eis) : Eis := ∏ i, U i
def others (U : ι → Eis) (i : ι) : Eis := ∏ j ∈ Finset.univ.erase i, U j

theorem unpack (U : ι → Eis) (i : ι) : U i*others U i=whole U :=
  Finset.mul_prod_erase _ U (Finset.mem_univ _)

theorem whole_cube (V : ι → Eis) : whole (fun i => V i^3)=(whole V)^3 :=
  Finset.prod_pow _ _ _

theorem whole_norm (U : ι → Eis) : (whole U).norm=∏ i, (U i).norm := by
  rw [whole,map_prod]

theorem whole_unit {m : ℤ} {U : ι → Eis} (u : ∀ i, IsCoprime (U i).norm m) :
    IsCoprime (whole U).norm m := by
  rw [whole_norm]
  exact IsCoprime.prod_left (fun i _ => u i)

theorem except_unit {m : ℤ} {U : ι → Eis} (j : ι)
    (u : ∀ i, i≠j → IsCoprime (U i).norm m) : IsCoprime (others U j).norm m := by
  rw [others,map_prod]
  exact IsCoprime.prod_left (fun i d => u i (Finset.mem_erase.mp d).1)

theorem whole_eq {m : ℤ} {U V : ι → Eis} (u : ∀ i, EqE m (U i) (V i)) :
    EqE m (whole U) (whole V) := by
  suffices ∀ s : Finset ι, EqE m (∏ i ∈ s, U i) (∏ i ∈ s, V i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using EqE.refl m 1
  | @insert i s j ih => rw [Finset.prod_insert j,Finset.prod_insert j];exact (u i).mul ih

theorem whole_one {m : ℤ} {U : ι → Eis} (u : ∀ i, EqE m 1 (U i)) :
    EqE m 1 (whole U) := Sync.eq_prod _ _ u

theorem others_one {m : ℤ} {U : ι → Eis} (u : ∀ i, EqE m 1 (U i)) (i : ι) :
    EqE m 1 (others U i) := Sync.eq_prod _ _ u

#print axioms whole_eq
#print axioms whole_unit

end Common

end ThreeCubesResearch.NX
