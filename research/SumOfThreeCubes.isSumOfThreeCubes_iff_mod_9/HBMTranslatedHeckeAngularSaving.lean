import HBMTranslatedHeckeEmbeddingChart

/-! Unconditional power saving for the full cubic-ideal generator
lattice with the actual finite Hecke residue and the actual
archimedean unit twist, uniformly in the scale and frequencies. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeAngularSaving
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting HBMTranslatedHeckeClass
  HBMTranslatedPrimitiveTriples HBMTranslatedSmallCRT HBMTranslatedHeckeSmoothBlocks
  HBMTranslatedHeckeGeneratorSaving HBMTranslatedHeckeLogOscillation HBMTranslatedHeckeArchCoordinates
  HBMTranslatedHeckeEmbeddingChart HBMTranslatedHeckeResidueGrid
open scoped nonZeroDivisors Classical NNReal
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

theorem angular_saving (q : ℕ) [NeZero q] (Y : ℝ) (qy : (q:ℝ)≤Y) (e : J.val≃ₗ[ℤ]Vec)
    (α : idealSet K J) (cop : (represented K J α).val⊔Ideal.span {(q:𝓞 K)}=⊤)
    (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (nontrivial : χ≠1)
    (t : Fin (NumberField.Units.rank K)→ℝ) (F : (Fin 3→ℝ)→ℂ) {L δ : ℝ≥0}
    (dp : 0<δ) (lip : LipschitzWith L F) (amp : ∀ x,‖F x‖≤1)
    (support : ∀ x,F x≠0 → ∀ i,-1≤x i ∧ x i≤1)
    (away : ∀ x,F x≠0 → ∀ w,(δ:ℝ)≤‖form e w x‖) :
    ‖∑' x : J.val,χ (scalar _ α cop x)*F (scaled Y (e x))*archValue t (x.val:K)‖≤
      216*((L+(∑ w,‖frequencies K t w‖₊*size e w)/δ:ℝ≥0):ℝ)*q*Y^2 := by
  let G (u : Fin 3→ℝ) := F u*phase (angle (form e) (frequencies K t) u)
  have gs (u) (ne : G u≠0) := support u (left_ne_zero_of_mul ne)
  have gl := weighted (form e) (frequencies K t) (size e) (lipschitz e) dp F lip amp away
  have h := saving q Y qy e α cop χ nontrivial G gl gs
  let vweight (v : Vec) := χ (grid q e α cop (residue q v))*G (scaled Y v)
  change ‖∑' v : Vec,vweight v‖≤_ at h
  rw [←e.toEquiv.tsum_eq vweight] at h
  apply le_trans (le_of_eq ?_) h
  congr 1;apply tsum_congr;intro x
  have yp := (show (0:ℝ)<q by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)).trans_le qy
  change _=χ (grid q e α cop (residue q (e x)))*(F _*phase _)
  rw [evaluate,actual_scaled e t yp,element,show e.symm (e.toEquiv x)=x from e.symm_apply_apply x,mul_assoc]
  rfl

#print axioms angular_saving
end ThreeCubesResearch.HBMTranslatedHeckeAngularSaving
