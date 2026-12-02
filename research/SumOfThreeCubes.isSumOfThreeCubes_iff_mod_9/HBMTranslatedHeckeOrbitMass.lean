import HBMTranslatedHeckeUnitOrbits
import HBMTranslatedHeckeGeneratorOrbits

/-! The full lattice of generators above each actual integral ideal
carries exactly the same mass under the continuous unit window. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeOrbitMass
open NumberField NumberField.Units HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting
  HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeUnitWindow HBMTranslatedHeckeUnitOrbits
  HBMTranslatedHeckeGeneratorOrbits
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K] (J : NZ K)

def fieldUnit (x : Nonzero J) : Kˣ :=
  Units.mk0 (x.val.val:K) (by exact_mod_cast x.property)

def seed (I : ClassIdeals K J) : Nonzero J :=
  ⟨generator K J (base J I),HBMTranslatedHeckeClassRatio.nonzero _⟩

theorem translated (I : ClassIdeals K J) (u : (𝓞 K)ˣ) :
    fieldUnit J (multiply J (I,u))=fieldUnit J (seed J I)*unitMap K u := by
  apply Units.ext
  change (((u:𝓞 K)*(generator K J (base J I)).val:𝓞 K):K)=
    ((generator K J (base J I)).val:K)*((u:𝓞 K):K)
  push_cast;ring

def fiberEquiv (I : ClassIdeals K J) : (𝓞 K)ˣ≃{x : Nonzero J // target J x=I} :=
  Equiv.ofBijective (fun u => ⟨multiply J (I,u),same J I u⟩) (by
    constructor
    · intro u v eq
      exact congrArg Prod.snd ((unique J).1 (congrArg Subtype.val eq))
    · intro x
      obtain ⟨⟨I',u⟩,eq⟩ := (unique J).2 x.val
      have cl := congrArg (target J) eq
      rw [same,x.property] at cl
      subst I';exact ⟨u,Subtype.ext eq⟩)

def mass (x : Nonzero J) : ℝ := window (coord K (fieldUnit J x))

theorem fiber_mass (I : ClassIdeals K J) :
    ∑' x : {x : Nonzero J // target J x=I},mass J x.val=(torsionOrder K:ℝ) := by
  rw [←(fiberEquiv J I).tsum_eq (fun x => mass J x.val)]
  change (∑' u : (𝓞 K)ˣ,window (coord K (fieldUnit J (multiply J (I,u)))))=_
  simp only [translated]
  exact orbit K (fieldUnit J (seed J I))

#print axioms fiber_mass
end ThreeCubesResearch.HBMTranslatedHeckeOrbitMass
