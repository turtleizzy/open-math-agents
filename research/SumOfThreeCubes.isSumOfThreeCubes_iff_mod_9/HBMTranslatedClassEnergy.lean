import HBMTranslatedClassRepresentatives
import HBMTranslatedIdealCoefficients

/-! Squared grid energy for coefficients associated to a fixed ideal class,
with its generator multiplicity discharged by the torsion-order theorem. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedClassEnergy
open Finset NumberField NumberField.Units NumberField.mixedEmbedding
  NumberField.mixedEmbedding.fundamentalCone HBMTranslatedIdealCounting HBMTranslatedIdealRefinement
  HBMTranslatedClassRepresentatives

theorem cone_moment (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ,0≤C ∧ ∀ (J : NZ K) {A : Type*} [Fintype A] (V : ℕ) (L : ℝ) (_lp : 0≤L)
      (a : A→ℂ) (r : A→idealSet K J) (_inj : Set.InjOn r {x | a x≠0})
      (_size : ∀ x,a x≠0 → norm K (represented K J (r x))≤V)
      (_weight : ∀ x,a x≠0 → ‖a x‖≤L*(divs K (represented K J (r x))).card),
      (∑ x,‖a x‖^2) ≤ (torsionOrder K:ℝ)*L^2*(C*V*((Nat.log 2 V:ℝ)+1)^3) := by
  classical
  obtain ⟨C,hc,m⟩ := HBMTranslatedIdealMoment.second_moment K
  refine ⟨C,hc,?_⟩
  intro J A inst V L lp a r inj sz wt
  apply HBMTranslatedIdealCoefficients.coefficients K C V (torsionOrder K) L lp (m V) a _ sz wt
  intro I _
  let S := univ.filter fun x => a x≠0 ∧ represented K J (r x)=I
  let P := (S.image r).filter fun z => represented K J z=I
  apply (card_le_card_of_injOn (s:=S) (t:=P) r ?_ ?_).trans (fiber_bound K J _ I)
  · intro x hx
    exact mem_filter.2 ⟨mem_image_of_mem r hx,(mem_filter.1 hx).2.2⟩
  · intro x hx y hy e
    exact inj (mem_filter.1 hx).2.1 (mem_filter.1 hy).2.1 e

#print axioms cone_moment
end ThreeCubesResearch.HBMTranslatedClassEnergy
