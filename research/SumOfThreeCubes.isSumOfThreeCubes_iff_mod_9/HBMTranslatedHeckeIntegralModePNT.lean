import HBMTranslatedHeckeAngularPrincipalCriterion

/-! Every nonzero integral Fourier mode over a normalized finite-character
lift satisfies the short-annulus prime estimate, with no Euler-factor condition. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeIntegralModePNT
open NumberField NumberField.Units HBMTranslatedIdealCounting HBMTranslatedHeckeSmoothIdealSaving
  HBMTranslatedHeckeUnitTwist HBMTranslatedHeckePositivity HBMTranslatedHeckeIntegerHarmonics
  HBMTranslatedHeckeSharpDegreeOne FractionalIdeal
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]

theorem shifted_nonzero {t : Fin (rank K)→ℝ} (box : ∀ i,0≤t i ∧ t i<1)
    {k : Fin (rank K)→ℤ} (nz : k≠0) : t+integer k≠0 := by
  intro z;apply nz;ext i
  have h:=congrFun z i
  change t i+(k i:ℝ)=0 at h
  have l : (-1:ℝ)<k i := by linarith [(box i).2]
  have u : (k i:ℝ)≤0 := by linarith [(box i).1]
  have a : (-1:ℤ)<k i := by exact_mod_cast l
  have b : k i≤0 := by exact_mod_cast u
  change k i=0;omega

theorem modes (deg : Module.finrank ℚ K=3) :
    ∃ B c H₀ : ℝ,0<B ∧ 0<c ∧ 1≤H₀ ∧ ∀ k : Fin (rank K)→ℤ,k≠0 →
    ∃ ψ : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase,
      (∀ a : Kˣ,ψ (toPrincipalIdeal (𝓞 K) K a)=arch K (integer k) a) ∧
      ∀ (q : ℕ) [NeZero q] (_ : 1<q) (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ)
      (t : Fin (rank K)→ℝ) (_ : ∀ i,0≤t i ∧ t i<1) (ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase)
      (_ : HBMTranslatedHeckePositiveLift.Realizes (modulus q) χ t ν) (H Z : ℝ),
      H₀≤H → (q:ℝ)*(1+‖t+integer k‖)≤Real.exp H → Real.exp (H^2)≤Z → Z≤2*Real.exp (H^2) →
      let a:=imprimitive (modulus (K:=K) q).val (ν/ψ)
      ‖prime a Z-prime a (Real.exp (H^2))‖≤B*Real.exp (H^2-c*H) := by
  obtain ⟨B,c,H₀,bp,cp,base,count⟩:=HBMTranslatedHeckeFullSharpAnnulus.nonreal deg
  refine ⟨B,c,H₀,bp,cp,base,?_⟩
  intro k kn
  obtain ⟨ψ,char,all⟩:=HBMTranslatedHeckeIntegerHarmonics.shift k
  refine ⟨ψ,char,?_⟩
  intro q inst ql χ t box ν r H Z hh level lo hi
  have hs:=all (modulus q) χ t ν r
  have nc:=HBMTranslatedHeckeAngularPrincipalCriterion.nonreal deg q ql χ _ (shifted_nonzero box kn) _ hs
  exact count q ql χ _ _ hs nc H Z hh level lo hi

#print axioms modes
end ThreeCubesResearch.HBMTranslatedHeckeIntegralModePNT
