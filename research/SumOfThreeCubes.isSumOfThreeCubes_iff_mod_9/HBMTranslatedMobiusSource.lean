import HBMTranslatedMobiusCutoff
import HBMTranslatedMobiusSeparation

/-! Exact content sums in one ideal class reduce to the two-modulus
energy range (4.17) with an error of size XV divided by any fixed power
of log X. The unchanged congruences can depend on the first divisor. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedMobiusSource
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open Finset Matrix HBMTranslatedPrimitiveTriples HBMTranslatedNormalPlane
  HBMTranslatedIdealCounting HBMTranslatedIdealRefinement HBMTranslatedClassRepresentatives
  HBMTranslatedWeightedCrossTail HBMTranslatedMobiusSeparation HBMTranslatedPolylogParameters Filter
open scoped Matrix Classical

theorem truncation (K : Type*) [Field K] [NumberField K] {A : ℝ} (ap : 0≤A) (k : ℕ) :
    ∀ᶠ X : ℝ in atTop,∀ (J : NZ K) (f : idealSet K J→Vec) (_inj : Function.Injective f)
    (T : Finset ℕ) (_pos : ∀ d∈T,0<d) (P : Finset (idealSet K J×idealSet K J)) (W D : ℕ) (L C V : ℝ)
    (_lp : 0≤L) (_cp : 0≤C) (_vp : 0<V) (_size : (W:ℝ)^3≤C*V)
    (_wide : HBMTranslatedWideCutoff.cutoff X V (tau X)≤D)
    (g : ℕ→(idealSet K J×idealSet K J)→ℂ)
    (_wt : ∀ d∈T,∀ p∈P,‖g d p‖≤L^2*(divs K (represented K J p.1)).card*(divs K (represented K J p.2)).card)
    (_non : ∀ p∈P,f p.1 ⨯₃ f p.2≠0) (_ht : ∀ p∈P,mag (f p.1)≤W ∧ mag (f p.2)≤W)
    (_bound : 2*(W:ℝ)^2≤X^A)
    (_norms : ∀ p∈P,(norm K (represented K J p.1):ℝ)≤X^A ∧ (norm K (represented K J p.2):ℝ)≤X^A),
    let m := fun p : idealSet K J×idealSet K J => sz (f p.1,f p.2)
    (∑ d∈T,‖∑ p∈P.filter (fun p => m p=d),g d p‖)≤
      (∑ t∈(T×ˢIcc 1 (2*W^2)).filter (fun t => t.1*t.2<D),‖part P m g t.1 t.2‖)+
       16848*C^2*L^2*X*V/(Real.log X)^k := by
  filter_upwards [HBMTranslatedMobiusCutoff.source K ap k] with X tail
  intro J f inj T tpos P W D L C V lp cp vp size wide g wt nz ht lim norms
  let m (p : idealSet K J×idealSet K J) := sz (f p.1,f p.2)
  let H := 2*W^2
  let M := T×ˢIcc 1 H
  let a (t : ℕ×ℕ) (p : idealSet K J×idealSet K J) := if D≤t.1*t.2 ∧ t.1*t.2∣m p then g t.1 p else 0
  have height (p) (hp : p∈P) : 0< m p ∧ m p≤H := by
    have am := HBMTranslatedNormalShell.magnitude (ht p hp).1 (ht p hp).2 (le_refl (m p))
    exact ⟨(content_bounds (nz p hp) (entry_le_mag _)).1,
      (Nat.le_mul_of_pos_right _ (HBMTranslatedNormalShell.mag_normal (nz p hp))).trans am⟩
  have upper := tail J f inj M P W D L C V lp cp vp size wide a
    (by
      intro t ht p hp
      dsimp only [a];split
      · exact wt t.1 (mem_product.1 ht).1 p hp
      · rw [norm_zero];positivity)
    (by
      intro t ht p hp non
      dsimp only [a] at non
      split at non
      · rename_i h;exact ⟨h.2,h.1⟩
      · contradiction) nz ht lim norms
  exact (truncate P m g T H D tpos height).trans (add_le_add le_rfl upper)

#print axioms truncation
end ThreeCubesResearch.HBMTranslatedMobiusSource
