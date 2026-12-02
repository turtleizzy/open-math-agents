import HBMTranslatedHeckeResidueLift
import Mathlib.NumberTheory.MulChar.Lemmas

/-! Finite multiplicative characters in (7.1) have their original
complex values in the same phase group used for the ideal extension. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePhase
open HBMTranslatedHeckeUnitTwist AddCircle
open scoped Classical
def unitCircle : Phase≃*Circle where
  toFun z := (AddCircle.homeomorphCircle (T:=1) one_ne_zero) z.toAdd
  invFun u := Multiplicative.ofAdd ((AddCircle.homeomorphCircle (T:=1) one_ne_zero).symm u)
  left_inv z := (AddCircle.homeomorphCircle (T:=1) one_ne_zero).symm_apply_apply z.toAdd
  right_inv u := (AddCircle.homeomorphCircle (T:=1) one_ne_zero).apply_symm_apply u
  map_mul' x y := by
    change (AddCircle.homeomorphCircle (T:=1) one_ne_zero) (x.toAdd+y.toAdd)=
      (AddCircle.homeomorphCircle (T:=1) one_ne_zero) x.toAdd*(AddCircle.homeomorphCircle (T:=1) one_ne_zero) y.toAdd
    simp only [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_add]

variable {M : Type*} [CommRing M] [Finite M]

def asCircle (χ : MulChar M ℂ) : Mˣ→*Circle where
  toFun u := ⟨χ u,mem_sphere_zero_iff_norm.2 (by
    let : Fintype Mˣ := Fintype.ofFinite _
    exact Complex.norm_eq_one_of_mem_rootsOfUnity (MulChar.apply_mem_rootsOfUnity (χ:=χ) u))⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (map_mul χ (x:M) (y:M))

def asPhase (χ : MulChar M ℂ) : Mˣ→*Phase := unitCircle.symm.toMonoidHom.comp (asCircle χ)

theorem complex_value (χ : MulChar M ℂ) (u : Mˣ) :
    ((unitCircle (asPhase χ u):Circle):ℂ)=χ u := by
  change ((unitCircle (unitCircle.symm (asCircle χ u)):Circle):ℂ)=_
  rw [unitCircle.apply_symm_apply];rfl

#print axioms complex_value
end ThreeCubesResearch.HBMTranslatedHeckePhase
