import HBMTranslatedHeckeOrbitMass
import Mathlib.Analysis.Complex.Basic

/-! Exact unfolding of each finite ideal-class sum against the
continuous partition of unity on all of its lattice generators. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeOrbitUnfold
open NumberField NumberField.Units HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting
  HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeUnitWindow HBMTranslatedHeckeUnitOrbits
  HBMTranslatedHeckeGeneratorOrbits HBMTranslatedHeckeOrbitMass Finset
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K] (J : NZ K)

theorem piece (I : ClassIdeals K J) (a : ℂ) :
    HasSum (fun x : Nonzero J => if target J x=I then a*(mass J x:ℂ) else 0)
      (a*(torsionOrder K:ℂ)) := by
  let E := {x : Nonzero J | target J x=I}
  have h : HasSum (fun x : E => mass J x.val) (torsionOrder K:ℝ) := by
    have eq := fiber_mass J I
    have nz : (torsionOrder K:ℝ)≠0 := by exact_mod_cast torsionOrder_ne_zero K
    have ab : Summable (fun x : E => mass J x.val) := by
      by_contra hn;exact (eq.trans_ne nz) (tsum_eq_zero_of_not_summable hn)
    exact ab.hasSum_iff.2 eq
  have z := (Complex.hasSum_ofReal.2 h).mul_left a
  have w : HasSum (E.indicator (fun x => a*(mass J x:ℂ))) (a*(torsionOrder K:ℂ)) :=
    hasSum_subtype_iff_indicator.1 (by simpa only [Function.comp_def,Complex.ofReal_natCast] using z)
  exact w.congr_fun (fun x => by simp [E,Set.indicator_apply])

theorem unfold_sum (W : Finset (ClassIdeals K J)) (a : ClassIdeals K J→ℂ) :
    (∑' x : Nonzero J,if target J x∈W then a (target J x)*(mass J x:ℂ) else 0)=
      (∑ I∈W,a I)*(torsionOrder K:ℂ) := by
  have h : HasSum (fun x : Nonzero J => ∑ I∈W,if target J x=I then a I*(mass J x:ℂ) else 0)
      (∑ I∈W,a I*(torsionOrder K:ℂ)) := by
    induction W using Finset.induction with
    | empty => simp
    | @insert I W off ih =>
      simpa only [sum_insert off] using (piece J I (a I)).add ih
  rw [Finset.sum_mul]
  apply HasSum.tsum_eq
  apply h.congr_fun
  intro x;simp

#print axioms unfold_sum
end ThreeCubesResearch.HBMTranslatedHeckeOrbitUnfold
