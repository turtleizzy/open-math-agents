import HBMTranslatedHeckeRamifiedScalars

/-! Even residue characters induce actual ideal characters after a bounded
unit-frequency twist without an archimedean sign correction, in every
ideal class, including the zeros at primes dividing the modulus. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeEvenLift
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting HBMTranslatedHeckeClass
  HBMTranslatedHeckeClassRatio HBMTranslatedHeckeResidueLift HBMTranslatedHeckeUnitTwist
  HBMTranslatedHeckeOdd HBMTranslatedHeckePhase HBMTranslatedHeckeCharacters
  HBMTranslatedHeckeGeneratorOrbits HBMTranslatedHeckeOrbitMass HBMTranslatedHeckeAllRatios
  HBMTranslatedHeckeRamifiedScalars FractionalIdeal
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

def value (z : Phase) : ℂ := ((unitCircle z:Circle):ℂ)

theorem value_one : value 1=1 := by simp [value]
theorem value_mul (a b : Phase) : value (a*b)=value a*value b := by simp [value]
theorem value_div (a b : Phase) : value (a/b)=value a/value b := by simp [value]
theorem value_inv (a : Phase) : value a⁻¹=(value a)⁻¹ := by simp [value]
theorem value_norm (a : Phase) : ‖value a‖=1 := Circle.norm_coe _
theorem value_ne_zero (a : Phase) : value a≠0 := by intro nz;simpa [nz] using value_norm a

def idealValue (Q : Ideal (𝓞 K)) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase) (I : NZ K) : ℂ :=
  if I.val⊔Q=⊤ then value (ν (FractionalIdeal.mk0 K I)) else 0

theorem lift (Q : NZ K) (proper : Q.val≠⊤) (odd : Odd (Module.finrank ℚ K))
    (χ : MulChar ((𝓞 K)⧸Q.val) ℂ) (even : χ (-1)=1) :
    ∃ t : Fin (NumberField.Units.rank K)→ℝ,∃ ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase,
    (∀ i,0≤t i ∧ t i<1) ∧ ∀ (α : idealSet K J) (ca : (represented K J α).val⊔Q.val=⊤),
      ∃ c : ℂ,‖c‖=1 ∧ ∀ x : Nonzero J,
        χ (scalar Q.val α ca x.val)/value (arch K t (fieldUnit J x)) =
          c*idealValue Q.val ν (target J x).val := by
  let : Finite ((𝓞 K)⧸Q.val) := finite_modulus Q
  obtain ⟨χK,t,ν,ht,extend,spec⟩ := ideal_lift Q.val odd (asPhase χ)
  have neg : χK (-1)=1 := by
    let u := ringUnit Q.val (-1)
    have h := extend u
    have field : liftField Q.val u=(-1:Kˣ) := _root_.Units.ext (by simp [u,liftField,ringUnit])
    rw [field] at h
    rw [h]
    apply unitCircle.injective
    apply Subtype.ext
    have g := complex_value χ (liftResidue Q.val u)
    change _ = ((unitCircle 1:Circle):ℂ)
    rw [g,map_one,Circle.coe_one]
    simpa [u,ringUnit,liftResidue] using even
  have noSign (z : Kˣ) : χK (parity K z)=1 := by
    unfold parity;simp only [MonoidHom.coe_mk,OneHom.coe_mk];split <;> simp [neg]
  refine ⟨t,ν,ht,?_⟩
  intro α ca
  let a := value (ν (FractionalIdeal.mk0 K (represented K J α)))
  let b := value (arch K t (genField α))
  refine ⟨1/(a*b),by simp [a,b,value_norm],?_⟩
  intro x
  by_cases good : (target J x).val.val⊔Q.val=⊤
  · obtain ⟨r,s,eq,ev⟩ := ratio Q.val proper α ca x good
    have h := spec r s
    dsimp only at h
    rw [eq,←ideal_ratio,noSign,_root_.div_one] at h
    have v := congrArg value h
    rw [map_div, value_div, value_div, show value (asPhase χ (liftResidue Q.val r/liftResidue Q.val s))=
        χ (((liftResidue Q.val r/liftResidue Q.val s):((𝓞 K)⧸Q.val)ˣ):((𝓞 K)⧸Q.val)) from complex_value _ _,ev,
      map_div,value_div] at v
    rw [idealValue,if_pos good]
    dsimp only [a,b]
    field_simp [value_ne_zero] at v ⊢
    linear_combination -v
  · rw [omitted Q.val α ca χ x good,zero_div,idealValue,if_neg good,mul_zero]

#print axioms lift
end ThreeCubesResearch.HBMTranslatedHeckeEvenLift
