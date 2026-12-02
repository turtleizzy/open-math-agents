import HBMTranslatedHeckeIdealSublattice
import HBMTranslatedHeckeWeight
import HBMTranslatedHeckePositiveUnfold
import HBMTranslatedHeckePositiveSaving
import HBMTranslatedHeckePositiveLift
import HBMTranslatedHeckeUniformClassSaving

/-! Exact positive-generator unfolding with any prescribed ideal divisor. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeRestrictedOrbit
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone NumberField.Units
  HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting HBMTranslatedHeckeClass
  HBMTranslatedPrimitiveTriples HBMTranslatedHeckeEmbeddingChart HBMTranslatedHeckeArchCoordinates
  HBMTranslatedHeckeGeneratorOrbits HBMTranslatedHeckeOrbitMass HBMTranslatedHeckeUnitTwist
  HBMTranslatedHeckeEvenLift HBMTranslatedHeckeRadialSaving HBMTranslatedHeckeRadialUnfold
  HBMTranslatedHeckePhase HBMTranslatedHeckeHalfOrbit HBMTranslatedHeckePositiveSaving
  HBMTranslatedHeckeSmoothIdealSaving Finset
open scoped nonZeroDivisors Classical NNReal
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

theorem restricted (odd : Odd (Module.finrank ℚ K)) (Q : NZ K)
    (χ : MulChar ((𝓞 K)⧸Q.val) ℂ) (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
    (h : HBMTranslatedHeckePositiveLift.Realizes Q χ t ν) (α : idealSet K J)
    (cop : (represented K J α).val⊔Q.val=⊤) :
    ∃ c : ℂ,‖c‖=1 ∧ ∀ (A : NZ K) (Y : ℝ),
    (∑' x : J.val,(if x.val∈J.val*A.val then χ (scalar Q.val α cop x) else 0)*
      positiveCoefficient Y x*archValue (-t) (x.val:K))=
    c*((∑' I : ClassIdeals K J,weights J Y (fun V => if A∣V then HBMTranslatedHeckeWeight.amplitude Q.val ν V else 0) I)*((torsionOrder K:ℂ)/2)) := by
  obtain ⟨c,hc,eval⟩ := h J α cop
  refine ⟨c,hc,?_⟩
  intro A Y
  let H (x : J.val) := (if x.val∈J.val*A.val then χ (scalar _ α cop x) else 0)*positiveCoefficient Y x*archValue (-t) (x.val:K)
  let f (V : NZ K) := if A∣V then HBMTranslatedHeckeWeight.amplitude Q.val ν V else 0
  have support : Function.support H ⊆ {x : J.val | x.val≠0} := by
    intro x hx
    change x.val≠0
    intro z
    apply hx
    dsimp only [H];rw [positiveCoefficient,dif_pos z,mul_zero,zero_mul]
  have un := HBMTranslatedHeckePositiveUnfold.radial J odd Y f
  change (∑' x : J.val,H x)=c*((∑' I : ClassIdeals K J,weights J Y f I)*((torsionOrder K:ℂ)/2))
  clear hc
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
  rw [HBMTranslatedHeckeIdealSublattice.membership J A x]
  dsimp only [f]
  by_cases div : A∣(target J x).val
  case neg => simp only [if_neg div,zero_mul,mul_zero]
  simp only [if_pos div]
  change _=c*(idealValue Q.val ν (target J x).val*_*(positiveMass J x:ℂ))
  let R : ℂ := HBMTranslatedHeckeRadialNorm.radial (J:=J) Y (target J x).val
  by_cases pos : 0<Algebra.norm ℚ (x.val.val:K)
  case neg =>
    change χ (scalar Q.val α cop x.val)*(R*(positiveMass J x:ℂ))*_=c*(idealValue Q.val ν (target J x).val*R*(positiveMass J x:ℂ))
    simp only [positiveMass,if_neg pos,Complex.ofReal_zero,mul_zero,zero_mul]
  have ev := eval x pos
  rw [div_eq_mul_inv] at ev
  let M : ℂ := positiveMass J x
  let P := (HBMTranslatedHeckeEvenLift.value (arch K t (fieldUnit J x)))⁻¹
  change χ (scalar Q.val α cop x.val)*(R*M)*P=c*(idealValue Q.val ν (target J x).val*R*M)
  calc
    _ = (χ (scalar Q.val α cop x.val)*P)*(R*M) := by ring
    _ = _ := by rw [show χ (scalar Q.val α cop x.val)*P=_ from ev];ring

#print axioms restricted
end ThreeCubesResearch.HBMTranslatedHeckeRestrictedOrbit
