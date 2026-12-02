import HBMTranslatedHeckeLineNonvanishing

/-! Every Fourier mode of the source's unit torus descends to a genuine
ideal character. Translating the bounded correction by an arbitrary
integral vector preserves the exact positive-generator identity. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeIntegerHarmonics
open NumberField NumberField.Units Finset HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting
  HBMTranslatedHeckeExtension HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeUnitOrbits
  HBMTranslatedHeckeGeneratorOrbits HBMTranslatedHeckeOrbitMass HBMTranslatedHeckeEvenLift
  HBMTranslatedHeckePositiveLift FractionalIdeal
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

def integer (k : Fin (rank K)→ℤ) (i : Fin (rank K)) : ℝ := k i

theorem unit (k : Fin (rank K)→ℤ) (u : (𝓞 K)ˣ) : arch K (integer k) (unitMap K u)=1 := by
  obtain ⟨c,rfl⟩ := (unitEquiv K).surjective u
  have eq (i) : coord K (unitMap K (unitEquiv K c)) i=(c.2 i:ℝ) := by
    have h := shifted K 1 c i
    have z : coord K 1 i=0 := (congrArg Multiplicative.toAdd (map_one (logCoord K i)))
    simpa only [one_mul,z,zero_add] using h
  apply Multiplicative.toAdd.injective
  change (((∑ i,(k i:ℝ)*coord K (unitMap K (unitEquiv K c)) i):ℝ):AddCircle (1:ℝ))=0
  apply (AddCircle.coe_eq_zero_iff (1:ℝ)).2
  refine ⟨∑ i,k i*c.2 i,?_⟩
  simp only [zsmul_eq_mul,mul_one,Int.cast_sum,Int.cast_mul,eq]

theorem descend (k : Fin (rank K)→ℤ) :
    ∃ ψ : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase,∀ a : Kˣ,
      ψ (toPrincipalIdeal (𝓞 K) K a)=arch K (integer k) a := by
  apply extension
  intro a ha
  obtain ⟨u,rfl⟩ := principal_kernel K ha
  exact unit k u

theorem arch_add (t v : Fin (rank K)→ℝ) (a : Kˣ) :
    arch K (t+v) a=arch K t a*arch K v a := by
  apply Multiplicative.toAdd.injective
  change (((∑ i,(t+v) i*coord K a i):ℝ):AddCircle (1:ℝ))=
    (((∑ i,t i*coord K a i):ℝ):AddCircle (1:ℝ))+(((∑ i,v i*coord K a i):ℝ):AddCircle (1:ℝ))
  simp only [Pi.add_apply,add_mul,sum_add_distrib,QuotientAddGroup.mk_add]

theorem principal (J : NZ K) (x : Nonzero J) :
    FractionalIdeal.mk0 K J*FractionalIdeal.mk0 K (target J x).val=
      toPrincipalIdeal (𝓞 K) K (fieldUnit J x) := by
  apply _root_.Units.ext
  simp only [_root_.Units.val_mul,FractionalIdeal.coe_mk0,coe_toPrincipalIdeal,←coeIdeal_mul,
    show J.val*(target J x).val.val=Ideal.span {x.val.val} from congrArg Subtype.val (generated J x),
    coeIdeal_span_singleton];rfl

theorem shift (k : Fin (rank K)→ℤ) :
    ∃ ψ : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase,
      (∀ a : Kˣ,ψ (toPrincipalIdeal (𝓞 K) K a)=arch K (integer k) a) ∧
      ∀ (Q : NZ K) (χ : MulChar ((𝓞 K)⧸Q.val) ℂ) (t : Fin (rank K)→ℝ)
        (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase),
      Realizes Q χ t ν → Realizes Q χ (t+integer k) (ν/ψ) := by
  obtain ⟨ψ,p⟩ := descend k
  refine ⟨ψ,p,?_⟩
  intro Q χ t ν r J α ca
  obtain ⟨c,hc,eq⟩ := r J α ca
  refine ⟨c/value (ψ (FractionalIdeal.mk0 K J)),by rw [norm_div,hc,value_norm,_root_.div_one],?_⟩
  intro x xp
  have e := congrArg value (p (fieldUnit J x))
  rw [←principal,map_mul,value_mul] at e
  have iv (I : NZ K) : idealValue Q.val (ν/ψ) I=idealValue Q.val ν I/value (ψ (FractionalIdeal.mk0 K I)) := by
    by_cases gc : I.val⊔Q.val=⊤ <;> simp [idealValue,gc,MonoidHom.div_apply,value_div]
  rw [arch_add,value_mul,←e,iv]
  have b := eq x xp
  field_simp [value_ne_zero] at b ⊢
  linear_combination b

#print axioms shift
end ThreeCubesResearch.HBMTranslatedHeckeIntegerHarmonics
