import HBMTranslatedHeckeAllClassSaving
import HBMTranslatedHeckeMellinRegularity

/-! Every nonprincipal finite character has one Hecke lift valid in every
ideal class. Uniformly in its parity, modulus and scale, its smoothed
ideal sum has a quadratic bound in the generator scale. Its genuine
Mellin transform is holomorphic in the two-thirds half-plane. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeAllClassUniform
open NumberField NumberField.Units HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting
  HBMTranslatedPrimitiveTriples HBMTranslatedHeckeEmbeddingChart HBMTranslatedHeckeArchCoordinates
  HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeEvenLift HBMTranslatedHeckeRadialUnfold
  HBMTranslatedHeckeSmoothIdealSaving HBMTranslatedHeckeUniformClassSaving HBMTranslatedHeckeRadialContinuity Finset
open scoped Classical nonZeroDivisors NNReal
variable {K : Type*} [Field K] [NumberField K]

theorem per_class (J : NZ K) (e : J.val ≃ₗ[ℤ]Vec) (odd : Odd (Module.finrank ℚ K)) :
    ∃ C : ℝ,0≤C ∧ ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (_ : χ≠1)
      (t : Fin (rank K)→ℝ) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
      (_ : ∀ i,0≤t i ∧ t i<1) (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν),
      ∀ (Y : ℝ), (q:ℝ)≤Y → ‖count J (idealValue (modulus (K:=K) q).val ν) Y‖≤C*q*Y^2 := by
  obtain ⟨L,δ,D,dp,hd,b⟩ := HBMTranslatedHeckeAllClassSaving.saving e odd
  let A := L+(∑ w,cap w*size e w)/δ
  refine ⟨2*(216*(A:ℝ)*D^2),by positivity,?_⟩
  intro q inst ql χ nχ t ν ht r Y qy
  have h := b q ql χ nχ t ν r Y qy
  change ‖count J _ Y‖*(_/2:ℝ)≤_ at h
  have freq : L+(∑ w,‖frequencies K (-t) w‖₊*size e w)/δ≤A := by
    dsimp only [A];gcongr with w;exact bounded _ ht _
  have tpos : (1:ℝ)≤torsionOrder K := by exact_mod_cast Nat.pos_of_ne_zero (torsionOrder_ne_zero K)
  have rhs : 216*((L+(∑ w,‖frequencies K (-t) w‖₊*size e w)/δ:ℝ≥0):ℝ)*q*(D*Y)^2 ≤
      216*(A:ℝ)*q*(D*Y)^2 := by gcongr
  nlinarith [mul_nonneg (norm_nonneg (count J (idealValue (modulus (K:=K) q).val ν) Y))
    (sub_nonneg.2 tpos),h.trans rhs]

theorem simultaneous (odd : Odd (Module.finrank ℚ K)) :
    ∃ C : (J : NZ K)→(J.val ≃ₗ[ℤ]Vec)→ℝ,(∀ J e,0≤C J e) ∧
      ∀ (q : ℕ) [NeZero q] (_ : 1<q) (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (_ : χ≠1),
      ∃ t : Fin (rank K)→ℝ,∃ ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase,
      (∀ i,0≤t i ∧ t i<1) ∧ HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν ∧
      ∀ (J : NZ K) (e : J.val ≃ₗ[ℤ]Vec),
        (∀ Y : ℝ,(q:ℝ)≤Y → ‖count J (idealValue (modulus (K:=K) q).val ν) Y‖≤C J e*q*Y^2) ∧
        ∀ s : ℂ,2/3<s.re → DifferentiableAt ℂ
          (fun z => mellin (count J (idealValue (modulus (K:=K) q).val ν)) (-3*z)) s := by
  choose C hC using fun (J : NZ K) (e : J.val ≃ₗ[ℤ]Vec) => per_class J e odd
  refine ⟨C,fun J e => (hC J e).1,?_⟩
  intro q inst ql χ nχ
  obtain ⟨t,ν,ht,r⟩ := HBMTranslatedHeckePositiveLift.exists_lift (modulus q) (proper q ql) odd χ
  refine ⟨t,ν,ht,r,?_⟩
  intro J e
  have b := (hC J e).2 q ql χ nχ t ν ht r
  exact ⟨b,fun s hs => HBMTranslatedHeckeMellinRegularity.cubic J _ b hs⟩

#print axioms simultaneous
end ThreeCubesResearch.HBMTranslatedHeckeAllClassUniform
