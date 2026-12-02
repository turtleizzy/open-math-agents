import HBMTranslatedHeckeOrbitUnfold
import HBMTranslatedHeckeGenerator

/-! The finite-to-Hecke character conversion for every nonzero
lattice generator, including arbitrarily large unit translates. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeAllRatios
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting HBMTranslatedHeckeClass
  HBMTranslatedHeckeClassRatio HBMTranslatedHeckeResidueLift HBMTranslatedHeckeUnitTwist
  HBMTranslatedHeckeOdd HBMTranslatedHeckePhase HBMTranslatedHeckeCharacters
  HBMTranslatedHeckeGeneratorOrbits HBMTranslatedHeckeOrbitMass FractionalIdeal
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

def ringUnit (Q : Ideal (𝓞 K)) (u : (𝓞 K)ˣ) : regular Q :=
  ⟨u,u.ne_zero,u.isUnit.map (Ideal.Quotient.mk Q)⟩

theorem scalar_mul_unit (Q : Ideal (𝓞 K)) (α : idealSet K J) (ca : (represented K J α).val⊔Q=⊤)
    (I : ClassIdeals K J) (u : (𝓞 K)ˣ) :
    scalar Q α ca (multiply J (I,u)).val=Ideal.Quotient.mk Q u*scalar Q α ca (generator K J (base J I)) := by
  obtain ⟨v,hv,mem⟩ := scalar_spec Q α ca (generator K J (base J I))
  symm;apply (quotient_unique Q α ca _).choose_spec.2
  refine ⟨u*v,by rw [map_mul,hv],?_⟩
  change (u:𝓞 K)*(generator K J (base J I)).val-(u*v)*(generator K J α).val∈_
  rw [mul_assoc,←mul_sub]
  exact (J.val*Q).mul_mem_left _ mem

theorem ratio (Q : Ideal (𝓞 K)) (proper : Q≠⊤) (α : idealSet K J)
    (ca : (represented K J α).val⊔Q=⊤) (x : Nonzero J) (good : (target J x).val.val⊔Q=⊤) :
    ∃ a b : regular Q,liftField Q a/liftField Q b=fieldUnit J x/genField α ∧
      (((liftResidue Q a/liftResidue Q b):((𝓞 K)⧸Q)ˣ):((𝓞 K)⧸Q))=scalar Q α ca x.val := by
  obtain ⟨⟨I,u⟩,rfl⟩ := (unique J).2 x
  rw [same] at good
  obtain ⟨a,b,eq,ev⟩ := regular_ratio Q proper α (base J I) ca (by simpa only [base_repr] using good)
  refine ⟨ringUnit Q u*a,b,?_,?_⟩
  · rw [map_mul,translated,show liftField Q (ringUnit Q u)=unitMap K u from _root_.Units.ext rfl,
      show fieldUnit J (seed J I)=genField (base J I) from rfl]
    rw [mul_div_assoc,eq];simp only [div_eq_mul_inv];ac_rfl
  · rw [map_mul,mul_div_assoc,_root_.Units.val_mul,ev,scalar_mul_unit]
    rfl

theorem ideal_ratio (α : idealSet K J) (x : Nonzero J) :
    FractionalIdeal.mk0 K (target J x).val/FractionalIdeal.mk0 K (represented K J α)=
      toPrincipalIdeal (𝓞 K) K (fieldUnit J x/genField α) := by
  have p : FractionalIdeal.mk0 K J*FractionalIdeal.mk0 K (target J x).val=
      toPrincipalIdeal (𝓞 K) K (fieldUnit J x) := by
    apply _root_.Units.ext
    simp only [_root_.Units.val_mul,FractionalIdeal.coe_mk0,coe_toPrincipalIdeal,←coeIdeal_mul,
      show J.val*(target J x).val.val=Ideal.span {x.val.val} from congrArg Subtype.val (generated J x),
      coeIdeal_span_singleton];rfl
  rw [map_div,←p,←HBMTranslatedHeckeClassRatio.principal,mul_div_mul_left_eq_div]

theorem character (Q : NZ K) (proper : Q.val≠⊤) (odd : Odd (Module.finrank ℚ K))
    (χ : MulChar ((𝓞 K)⧸Q.val) ℂ) :
    ∃ χK : Kˣ→*Phase,∃ t : Fin (NumberField.Units.rank K)→ℝ,
    ∃ ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase,
    (∀ i,0≤t i ∧ t i<1) ∧ ∀ (α : idealSet K J) (ca : (represented K J α).val⊔Q.val=⊤)
      (x : Nonzero J) (_ : (target J x).val.val⊔Q.val=⊤),let z:=fieldUnit J x/genField α
      χ (scalar Q.val α ca x.val)=((unitCircle (ν (FractionalIdeal.mk0 K (target J x).val/
        FractionalIdeal.mk0 K (represented K J α))*χK (parity K z)*arch K t z):Circle):ℂ) := by
  let : Finite ((𝓞 K)⧸Q.val) := finite_modulus Q
  obtain ⟨χK,t,ν,ht,_,spec⟩ := ideal_lift Q.val odd (asPhase χ)
  refine ⟨χK,t,ν,ht,?_⟩
  intro α ca x good
  obtain ⟨a,b,q,r⟩ := ratio Q.val proper α ca x good
  have h := spec a b
  dsimp only at h ⊢
  rw [q,←ideal_ratio] at h
  rw [←r,←complex_value,h]
  congr 2
  rw [mul_right_comm _ (χK _) (arch K t _),div_mul_cancel,div_mul_cancel]

#print axioms character
end ThreeCubesResearch.HBMTranslatedHeckeAllRatios
