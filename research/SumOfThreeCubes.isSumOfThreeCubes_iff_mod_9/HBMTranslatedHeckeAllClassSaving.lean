import HBMTranslatedHeckePositiveUnfold
import HBMTranslatedHeckePositiveSaving
import HBMTranslatedHeckePositiveLift
import HBMTranslatedHeckeUniformClassSaving

/-! A power saving for genuine smoothed ideal Hecke sums in every ideal
class of a cubic number field. The finite residue character is nonprincipal, with arbitrary parity. Frequency correction and all omitted Euler factors are exact. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeAllClassSaving
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone NumberField.Units
  HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting HBMTranslatedHeckeClass
  HBMTranslatedPrimitiveTriples HBMTranslatedHeckeEmbeddingChart HBMTranslatedHeckeArchCoordinates
  HBMTranslatedHeckeGeneratorOrbits HBMTranslatedHeckeOrbitMass HBMTranslatedHeckeUnitTwist
  HBMTranslatedHeckeEvenLift HBMTranslatedHeckeRadialSaving HBMTranslatedHeckeRadialUnfold
  HBMTranslatedHeckePhase HBMTranslatedHeckeHalfOrbit HBMTranslatedHeckePositiveSaving
  HBMTranslatedHeckeSmoothIdealSaving Finset
open scoped nonZeroDivisors Classical NNReal
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

theorem saving (e : J.val ≃ₗ[ℤ]Vec) (odd : Odd (Module.finrank ℚ K)) :
    ∃ (L δ : ℝ≥0) (D : ℝ),0<δ ∧ 1≤D ∧ ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (_ : χ≠1)
      (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
      (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν) (Y : ℝ) (_ : (q:ℝ)≤Y),
      ‖∑' I : ClassIdeals K J,weights J Y (idealValue (modulus (K:=K) q).val ν) I‖*(torsionOrder K/2:ℝ)≤
      216*((L+(∑ w,‖frequencies K (-t) w‖₊*size e w)/δ:ℝ≥0):ℝ)*q*(D*Y)^2 := by
  obtain ⟨L,δ,D,dp,hd,bound⟩ := HBMTranslatedHeckePositiveSaving.saving e
  refine ⟨L,δ,D,dp,hd,?_⟩
  intro q inst ql χ nχ t ν h Y qy
  let Q := modulus (K:=K) q
  obtain ⟨α,cop⟩ := HBMTranslatedHeckeRegularBase.exists_regular J Q (proper q ql)
  obtain ⟨c,hc,eval⟩ := h J α cop
  let H (x : J.val) := χ (scalar _ α cop x)*positiveCoefficient Y x*archValue (-t) (x.val:K)
  have support : Function.support H ⊆ {x : J.val | x.val≠0} := by
    intro x hx
    change x.val≠0
    intro z
    apply hx
    dsimp only [H];rw [positiveCoefficient,dif_pos z,mul_zero,zero_mul]
  have un := HBMTranslatedHeckePositiveUnfold.radial J odd Y (idealValue Q.val ν)
  have eq : (∑' x : J.val,H x)=c*((∑' I : ClassIdeals K J,weights J Y (idealValue Q.val ν) I)*((torsionOrder K:ℂ)/2)) := by
    rw [←tsum_subtype_eq_of_support_subset support,←un,←tsum_mul_left]
    apply tsum_congr
    intro x
    have nz : (x.val.val:K)≠0 := by exact_mod_cast x.property
    have arch_eq : archValue (-t) (x.val.val:K)=(value (arch K t (fieldUnit J x)))⁻¹ := by
      rw [archValue,dif_neg nz]
      change value (arch K (-t) (fieldUnit J x))=_
      rw [neg_arch,value_inv]
    dsimp only [H]
    rw [arch_eq,positiveCoefficient,dif_neg x.property,Complex.ofReal_mul,weights]
    let R : ℂ := HBMTranslatedHeckeRadialNorm.radial (J:=J) Y (target J x).val
    by_cases pos : 0<Algebra.norm ℚ (x.val.val:K)
    case neg =>
      change χ (scalar Q.val α cop x.val)*(R*(positiveMass J x:ℂ))*_=c*(idealValue Q.val ν (target J x).val*R*(positiveMass J x:ℂ))
      simp only [positiveMass,if_neg pos,Complex.ofReal_zero,mul_zero,zero_mul]
    have ev := eval x pos
    rw [div_eq_mul_inv] at ev
    let M : ℂ := positiveMass J x
    let A := (HBMTranslatedHeckeEvenLift.value (arch K t (fieldUnit J x)))⁻¹
    change χ (scalar Q.val α cop x.val)*(R*M)*A=c*(idealValue Q.val ν (target J x).val*R*M)
    calc
      _ = (χ (scalar Q.val α cop x.val)*A)*(R*M) := by ring
      _ = _ := by rw [show χ (scalar Q.val α cop x.val)*A=_ from ev];ring
  have b := bound q Y qy α cop χ nχ (-t)
  change ‖∑' x,H x‖≤_ at b
  simpa only [eq,norm_mul,hc,one_mul,norm_div,Complex.norm_natCast,Complex.norm_ofNat] using b


#print axioms saving
end ThreeCubesResearch.HBMTranslatedHeckeAllClassSaving
