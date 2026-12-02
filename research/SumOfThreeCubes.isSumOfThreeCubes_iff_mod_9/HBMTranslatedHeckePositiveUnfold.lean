import HBMTranslatedHeckeHalfOrbit
import Mathlib.Analysis.Complex.Basic

/-! Exact unfolding of each finite ideal-class sum against the
continuous partition of unity on all of its lattice generators. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePositiveUnfold
open NumberField NumberField.Units HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting
  HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeUnitWindow HBMTranslatedHeckeUnitOrbits
  HBMTranslatedHeckeGeneratorOrbits HBMTranslatedHeckeOrbitMass HBMTranslatedHeckeHalfOrbit HBMTranslatedHeckeRadialUnfold Finset
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K] (J : NZ K)

theorem piece (odd : Odd (Module.finrank ℚ K)) (I : ClassIdeals K J) (a : ℂ) :
    HasSum (fun x : Nonzero J => if target J x=I then a*(positiveMass J x:ℂ) else 0)
      (a*((torsionOrder K:ℂ)/2)) := by
  let E := {x : Nonzero J | target J x=I}
  have h : HasSum (fun x : E => positiveMass J x.val) ((torsionOrder K:ℝ)/2) := by
    exact HBMTranslatedHeckeHalfOrbit.half J odd I
  have z := (Complex.hasSum_ofReal.2 h).mul_left a
  have w : HasSum (E.indicator (fun x => a*(positiveMass J x:ℂ))) (a*((torsionOrder K:ℂ)/2)) :=
    hasSum_subtype_iff_indicator.1 (by simpa only [Function.comp_def,Complex.ofReal_natCast,Complex.ofReal_div,Complex.ofReal_ofNat] using z)
  exact w.congr_fun (fun x => by simp [E,Set.indicator_apply])

theorem unfold_sum (odd : Odd (Module.finrank ℚ K)) (W : Finset (ClassIdeals K J)) (a : ClassIdeals K J→ℂ) :
    (∑' x : Nonzero J,if target J x∈W then a (target J x)*(positiveMass J x:ℂ) else 0)=
      (∑ I∈W,a I)*((torsionOrder K:ℂ)/2) := by
  have h : HasSum (fun x : Nonzero J => ∑ I∈W,if target J x=I then a I*(positiveMass J x:ℂ) else 0)
      (∑ I∈W,a I*((torsionOrder K:ℂ)/2)) := by
    induction W using Finset.induction with
    | empty => simp
    | @insert I W off ih =>
      simpa only [sum_insert off] using (piece J odd I (a I)).add ih
  rw [Finset.sum_mul]
  apply HasSum.tsum_eq
  apply h.congr_fun
  intro x;simp

theorem radial (odd : Odd (Module.finrank ℚ K)) (Y : ℝ) (a : NZ K→ℂ) :
    (∑' x : Nonzero J,HBMTranslatedHeckeRadialUnfold.weights J Y a (target J x)*(positiveMass J x:ℂ)) =
      (∑' I : ClassIdeals K J,HBMTranslatedHeckeRadialUnfold.weights J Y a I)*((torsionOrder K:ℂ)/2) := by
    rw [HBMTranslatedHeckeRadialUnfold.restrict]
    apply Eq.trans _ (unfold_sum J odd (ideals J Y) (weights J Y a))
    apply tsum_congr;intro x
    by_cases h : target J x∈ideals J Y
    · rw [if_pos h]
    · rw [if_neg h]
      have bad : ¬HBMTranslatedIdealCounting.norm K (target J x).val≤cutoff (K:=K) Y := by simpa [ideals] using h
      have z : HBMTranslatedHeckeRadialNorm.radial (J:=J) Y (target J x).val=0 := by
        by_contra nz;exact bad (limited J Y _ nz)
      simp [weights,z]

#print axioms radial
#print axioms unfold_sum
end ThreeCubesResearch.HBMTranslatedHeckePositiveUnfold
