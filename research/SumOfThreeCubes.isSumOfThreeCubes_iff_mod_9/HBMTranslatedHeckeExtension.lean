import HBMTranslatedHeckeUnitTwist
import Mathlib.Algebra.Category.Grp.Injective

/-! Unit-invariant characters of the multiplicative group of a number
field extend to characters of its fractional ideals. Existence follows
from injectivity of the divisible additive circle; this does not assert
a prime ideal theorem for the resulting characters. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeExtension
open NumberField FractionalIdeal HBMTranslatedHeckeUnitTwist
open scoped nonZeroDivisors Classical

theorem extension {A B : Type*} [CommGroup A] [CommGroup B] (f : A→*B) (χ : A→*Phase)
    (triv : f.ker≤χ.ker) : ∃ ν : B→*Phase,∀ a,ν (f a)=χ a := by
  let u := QuotientGroup.kerLift f
  let g := QuotientGroup.lift f.ker χ triv
  obtain ⟨v,hv⟩ := (Module.Baer.of_divisible (AddCircle (1:ℝ))).extension_property_addMonoidHom
    u.toAdditive (QuotientGroup.kerLift_injective f) g.toAdditiveLeft
  refine ⟨v.toMultiplicativeRight,fun a => ?_⟩
  exact congrArg Multiplicative.ofAdd (DFunLike.congr_fun hv (Additive.ofMul (QuotientGroup.mk a)))

variable (K : Type*) [Field K] [NumberField K]

theorem principal_kernel {x : Kˣ} (h : toPrincipalIdeal (𝓞 K) K x=1) :
    ∃ u : (𝓞 K)ˣ,unitMap K u=x := by
  have eq : spanSingleton (𝓞 K)⁰ (1:K)=spanSingleton (𝓞 K)⁰ (x:K) := by
    simpa using (congrArg _root_.Units.val h).symm
  obtain ⟨u,hu⟩ := spanSingleton_eq_spanSingleton.1 eq
  exact ⟨u,_root_.Units.ext (by simpa [unitMap,_root_.Units.smul_def,Algebra.smul_def] using hu)⟩

theorem corrected_bounded (χ : Kˣ→*Phase) (tors : ∀ u∈NumberField.Units.torsion K,χ (unitMap K u)=1) :
    ∃ t : Fin (NumberField.Units.rank K)→ℝ,∃ ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase,
      (∀ i,0≤t i ∧ t i<1) ∧ ∀ x : Kˣ,ν (toPrincipalIdeal (𝓞 K) K x)=χ x/arch K t x := by
  obtain ⟨t,bt,kill⟩ := HBMTranslatedHeckeUnitTwist.kill_bounded K χ tors
  obtain ⟨ν,hn⟩ := extension (toPrincipalIdeal (𝓞 K) K) (χ/arch K t) (by
    intro x hx;obtain ⟨u,hu⟩ := principal_kernel K hx;exact hu ▸ kill u)
  exact ⟨t,ν,bt,hn⟩

theorem corrected_ideal (χ : Kˣ→*Phase) (tors : ∀ u∈NumberField.Units.torsion K,χ (unitMap K u)=1) :
    ∃ t : Fin (NumberField.Units.rank K)→ℝ,∃ ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase,
      ∀ x : Kˣ,ν (toPrincipalIdeal (𝓞 K) K x)=χ x/arch K t x := by
  obtain ⟨t,ν,_,h⟩ := corrected_bounded K χ tors
  exact ⟨t,ν,h⟩

#print axioms extension
#print axioms principal_kernel
#print axioms corrected_ideal
end ThreeCubesResearch.HBMTranslatedHeckeExtension
