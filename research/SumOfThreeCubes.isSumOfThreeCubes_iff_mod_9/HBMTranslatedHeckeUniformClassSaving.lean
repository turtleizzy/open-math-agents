import HBMTranslatedHeckeSmoothIdealSaving
import HBMTranslatedHeckeRegularBase

/-! A uniform cubic-field ideal-count cancellation estimate, with every
auxiliary constant independent of the modulus, scale and residue character. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeUniformClassSaving
open NumberField NumberField.Units HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting
  HBMTranslatedPrimitiveTriples HBMTranslatedHeckeEmbeddingChart HBMTranslatedHeckeArchCoordinates
  HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeEvenLift HBMTranslatedHeckeRadialUnfold
  HBMTranslatedHeckeSmoothIdealSaving HBMTranslatedHeckeRegularBase Finset
open scoped Classical nonZeroDivisors NNReal
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

def cap (w : InfinitePlace K) : ℝ≥0 := ‖2*Real.pi‖₊*∑ i,‖coefficients K i w‖₊

theorem bounded (t : Fin (rank K)→ℝ) (ht : ∀ i,0≤t i ∧ t i<1)
    (w : InfinitePlace K) : ‖frequencies K (-t) w‖₊≤cap w := by
  rw [frequencies,nnnorm_mul,cap]
  gcongr
  apply (nnnorm_sum_le _ _).trans
  apply sum_le_sum;intro i _
  rw [nnnorm_mul,Pi.neg_apply,nnnorm_neg]
  have ti : ‖t i‖₊≤1 := by
    change ‖t i‖≤(1:ℝ)
    rw [Real.norm_eq_abs,abs_of_nonneg (ht i).1];exact (ht i).2.le
  exact (mul_le_mul_of_nonneg_right ti (show 0 ≤ ‖coefficients K i w‖₊ from bot_le)).trans_eq (one_mul _)

theorem uniform (e : J.val ≃ₗ[ℤ]Vec) (odd : Odd (Module.finrank ℚ K)) :
    ∃ C : ℝ,0≤C ∧ ∀ (q : ℕ) [NeZero q] (_ : 1<q)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (_ : χ≠1) (_ : χ (-1)=1),
      ∃ t : Fin (rank K)→ℝ,∃ ν : (FractionalIdeal (𝓞 K)⁰ K)ˣ→*Phase,
      (∀ i,0≤t i ∧ t i<1) ∧ Realizes (J:=J) (modulus q) χ t ν ∧ ∀ (Y : ℝ), (q:ℝ)≤Y →
        ‖∑' I : ClassIdeals K J,weights J Y (idealValue (modulus (K:=K) q).val ν) I‖≤C*q*Y^2 := by
  obtain ⟨L,δ,D,dp,hd,b⟩ := HBMTranslatedHeckeSmoothIdealSaving.saving e odd
  let A := L+(∑ w,cap w*size e w)/δ
  refine ⟨216*(A:ℝ)*D^2,by positivity,?_⟩
  intro q inst ql χ nχ even
  obtain ⟨t,ν,ht,realizes,eq⟩ := b q ql χ nχ even
  obtain ⟨α,ca⟩ := exists_regular J (modulus q) (proper q ql)
  refine ⟨t,ν,ht,realizes,?_⟩
  intro Y qy
  have h := eq α ca Y qy
  have freq : L+(∑ w,‖frequencies K (-t) w‖₊*size e w)/δ≤A := by
    dsimp only [A];gcongr with w;exact bounded _ ht _
  have tpos : (1:ℝ)≤torsionOrder K := by exact_mod_cast Nat.pos_of_ne_zero (torsionOrder_ne_zero K)
  calc
    _ ≤ _ := (le_mul_of_one_le_right (norm_nonneg _) tpos).trans h
    _ ≤ 216*(A:ℝ)*q*(D*Y)^2 := by gcongr
    _ = _ := by ring

#print axioms uniform
end ThreeCubesResearch.HBMTranslatedHeckeUniformClassSaving
