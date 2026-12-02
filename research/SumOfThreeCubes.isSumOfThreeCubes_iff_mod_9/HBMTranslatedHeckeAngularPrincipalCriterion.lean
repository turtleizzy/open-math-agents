import HBMTranslatedHeckeArchPhaseSource
import HBMTranslatedHeckeAmplitudeExt
import HBMTranslatedHeckeFullSharpAnnulus

/-! A nonzero angular frequency always gives a nonreal ideal harmonic,
independently of the finite character and of the chosen ordinary class twist. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeAngularPrincipalCriterion
open NumberField NumberField.Units NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone Complex
  HBMTranslatedIdealCounting HBMTranslatedPrimitiveTriples HBMTranslatedClassRepresentatives
  HBMTranslatedHeckeSmoothIdealSaving HBMTranslatedHeckePositiveLift HBMTranslatedHeckeUnitTwist
  HBMTranslatedHeckeEvenLift HBMTranslatedHeckeWeight HBMTranslatedHeckePositivity HBMTranslatedHeckeClass
  HBMTranslatedHeckeGeneratorOrbits HBMTranslatedHeckeOrbitMass HBMTranslatedHeckeEmbeddingChart
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

theorem nonprincipal (deg : Module.finrank ℚ K=3) (q : ℕ) [NeZero q] (ql : 1<q)
    (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (t : Fin (rank K)→ℝ) (nt : t≠0)
    (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase) (r : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν) :
    imprimitive (modulus (K:=K) q).val ν≠imprimitive (modulus (K:=K) q).val 1 := by
  let Q:=modulus (K:=K) q
  let J:NZ K:=1
  let e: J.val≃ₗ[ℤ]Vec := (HBMTranslatedHeckeGlobalContinuation.basis deg J).some
  let o : Nonzero J:=⟨⟨1,by simp [J]⟩,one_ne_zero⟩
  obtain ⟨x,rc,hphase⟩:=HBMTranslatedHeckeArchPhaseSource.source e t nt q 2 (by norm_num) (HBMTranslatedSmallCRT.residue q (e o.val))
  have xn : (x.val:K)≠0 := by
    intro z;apply hphase;simp [archValue,z]
  have xi : x.val≠0 := fun z => xn (by rw [z];simp)
  let y : Nonzero J:=⟨⟨x.val^2,by simp [J]⟩,pow_ne_zero _ xi⟩
  have ro : (target J o).val=1 := by
    have z:=generated J o
    change (1:NZ K)*(target J o).val=span J o at z
    rw [one_mul] at z;rw [z];apply Subtype.ext
    change Ideal.span {(1:𝓞 K)}=1;simp
  obtain ⟨α,ca⟩:=HBMTranslatedHeckeRegularBase.exists_regular J Q (proper q ql)
  obtain ⟨c,hc,ev⟩:=r J α ca
  have op : 0<Algebra.norm ℚ (o.val.val:K) := by change 0<Algebra.norm ℚ (1:K);simp
  have yp : 0<Algebra.norm ℚ (y.val.val:K) := by
    change 0<Algebra.norm ℚ ((x.val:K)^2)
    rw [map_pow];exact sq_pos_of_ne_zero (fun z => xn (Algebra.norm_eq_zero_iff.1 z))
  have co : scalar Q.val α ca y.val=scalar Q.val α ca o.val := by
    apply (scalar_equal Q.val α ca _ _).2
    have cm := (HBMTranslatedHeckeRough.coordinate_class q e _ _).1 rc
    change x.val-1∈(1:Ideal (𝓞 K))*Q.val at cm
    change x.val^2-1∈(1:Ideal (𝓞 K))*Q.val
    rw [one_mul] at cm ⊢
    rw [show x.val^2-1=(x.val+1)*(x.val-1) by ring]
    exact Q.val.mul_mem_left _ cm
  have fo : fieldUnit J o=1 := by ext;change (1:K)=1;rfl
  have at1:=ev o op
  rw [ro,fo,map_one,value_one,div_one] at at1
  have aone : idealValue Q.val ν 1=1 := (amplitude Q.val ν).map_one
  rw [aone,mul_one] at at1
  have g:=ev y yp
  rw [co,at1] at g
  intro principal
  have agreement:=DFunLike.congr_fun (HBMTranslatedHeckeAmplitudeExt.ext Q.val ν 1 principal) (target J y).val
  change idealValue Q.val ν (target J y).val=idealValue Q.val 1 (target J y).val at agreement
  rw [agreement] at g
  have cn : c≠0 := by intro z;rw [z,norm_zero] at hc;norm_num at hc
  have den:=value_ne_zero (arch K t (fieldUnit J y))
  have cop : (target J y).val.val⊔Q.val=⊤ := by
    by_contra no
    have z : idealValue Q.val 1 (target J y).val=0 := if_neg no
    rw [z,mul_zero] at g;exact div_ne_zero cn den g
  have v : idealValue Q.val 1 (target J y).val=1 := by simp [idealValue,cop,value_one]
  rw [v,mul_one] at g
  have phase1 : value (arch K t (fieldUnit J y))=1 := by
    have h:=(div_eq_iff den).1 g
    apply mul_left_cancel₀ cn (show c*value (arch K t (fieldUnit J y))=c*1 by rw [←h,mul_one])
  let a:Kˣ:=Units.mk0 (x.val:K) xn
  have ya : fieldUnit J y=a^2 := by ext;change ((x.val^2:𝓞 K):K)=(x.val:K)^2;push_cast;rfl
  apply hphase
  rw [ya,map_pow] at phase1
  rw [archValue,dif_neg xn]
  change (HBMTranslatedHeckeEvenLift.value (arch K t a))^2=1
  simpa only [HBMTranslatedHeckeEvenLift.value,map_pow,Circle.coe_pow] using phase1

theorem nonreal (deg : Module.finrank ℚ K=3) (q : ℕ) [NeZero q] (ql : 1<q)
    (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (t : Fin (rank K)→ℝ) (nt : t≠0)
    (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase) (r : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν) :
    imprimitive (modulus (K:=K) q).val (ν^2)≠imprimitive (modulus (K:=K) q).val 1 := by
  apply nonprincipal deg q ql (χ^2) (fun i => 2*t i) _ (ν^2) (HBMTranslatedHeckeArbitraryLift.square _ _ _ _ r)
  intro z;apply nt;ext i;have h:=congrFun z i;change 2*t i=0 at h;change t i=0;linarith

#print axioms nonreal
end ThreeCubesResearch.HBMTranslatedHeckeAngularPrincipalCriterion
