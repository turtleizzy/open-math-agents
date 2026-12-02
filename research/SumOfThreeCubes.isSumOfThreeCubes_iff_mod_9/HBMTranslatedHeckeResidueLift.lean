import HBMTranslatedHeckeOdd

/-! The finite unit character of O/Q is first defined on ratios of
nonzero elements prime to Q, then extended to K×. The ideal character
with archimedean correction agrees with it at every admissible pair
of numerator and denominator. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeResidueLift
open NumberField HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeExtension HBMTranslatedHeckeOdd
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

def regular (Q : Ideal (𝓞 K)) : Submonoid (𝓞 K) where
  carrier := {a | a≠0 ∧ IsUnit (Ideal.Quotient.mk Q a)}
  one_mem' := by simp
  mul_mem' := by rintro a b ⟨an,au⟩ ⟨bn,bu⟩;exact ⟨mul_ne_zero an bn,by rw [map_mul];exact au.mul bu⟩

def liftField (Q : Ideal (𝓞 K)) : regular Q→*Kˣ where
  toFun a := _root_.Units.mk0 ((a.val:𝓞 K):K) (by exact_mod_cast a.property.1)
  map_one' := _root_.Units.ext (by simp)
  map_mul' a b := _root_.Units.ext (by simp)

def liftResidue (Q : Ideal (𝓞 K)) : regular Q→*((𝓞 K)⧸Q)ˣ where
  toFun a := a.property.2.unit
  map_one' := _root_.Units.ext (by simp)
  map_mul' a b := _root_.Units.ext (by simp)

theorem field_inj (Q : Ideal (𝓞 K)) : Function.Injective (liftField Q) := by
  intro a b eq
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg _root_.Units.val eq

def ratios {M A B : Type*} [CommMonoid M] [CommGroup A] [CommGroup B] (f : M→*A) (g : M→*B) :
    Subgroup (A×B) where
  carrier := {x | ∃ a b : M,x=(f a/f b,g a/g b)}
  one_mem' := ⟨1,1,by ext <;> simp⟩
  mul_mem' := by rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩;exact ⟨a*c,b*d,by ext <;> simp [div_mul_div_comm]⟩
  inv_mem' := by rintro _ ⟨a,b,rfl⟩;exact ⟨b,a,by ext <;> simp⟩

theorem finite_lift (Q : Ideal (𝓞 K)) (χ : ((𝓞 K)⧸Q)ˣ→*Phase) :
    ∃ χK : Kˣ→*Phase,∀ a : regular Q,χK (liftField Q a)=χ (liftResidue Q a) := by
  let H := ratios (liftField Q) (liftResidue Q)
  let f := (MonoidHom.fst Kˣ ((𝓞 K)⧸Q)ˣ).comp H.subtype
  let g := χ.comp ((MonoidHom.snd Kˣ ((𝓞 K)⧸Q)ˣ).comp H.subtype)
  have ker : f.ker≤g.ker := by
    intro v hv
    obtain ⟨a,b,e⟩ := v.property
    change v.val.1=1 at hv
    rw [e] at hv
    have ab := field_inj Q (div_eq_one.1 hv)
    change χ v.val.2=1
    simp [e,ab]
  obtain ⟨χK,hχ⟩ := extension f g ker
  refine ⟨χK,fun a => ?_⟩
  let v : H := ⟨(liftField Q a,liftResidue Q a),a,1,by simp⟩
  exact hχ v

theorem ideal_lift (Q : Ideal (𝓞 K)) (odd : Odd (Module.finrank ℚ K)) (χ : ((𝓞 K)⧸Q)ˣ→*Phase) :
    ∃ χK : Kˣ→*Phase,∃ t : Fin (NumberField.Units.rank K)→ℝ,
    ∃ ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase,
    (∀ i,0≤t i ∧ t i<1) ∧ (∀ a : regular Q,χK (liftField Q a)=χ (liftResidue Q a)) ∧
    ∀ a b : regular Q,let x:=liftField Q a/liftField Q b
      ν (toPrincipalIdeal (𝓞 K) K x)=χ (liftResidue Q a/liftResidue Q b)/χK (parity K x)/arch K t x := by
  obtain ⟨χK,finite⟩ := finite_lift Q χ
  obtain ⟨t,ν,bt,eq⟩ := all_bounded K odd χK
  refine ⟨χK,t,ν,bt,finite,fun a b => ?_⟩
  dsimp only
  rw [eq]
  simp only [map_div,finite]

#print axioms field_inj
#print axioms finite_lift
#print axioms ideal_lift
end ThreeCubesResearch.HBMTranslatedHeckeResidueLift
