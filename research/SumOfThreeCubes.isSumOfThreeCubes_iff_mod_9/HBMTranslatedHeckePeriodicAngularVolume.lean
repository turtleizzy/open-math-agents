import HBMTranslatedHeckePeriodicVolume
import HBMTranslatedHeckeAngularSaving

/-! Cubic volume term for a genuine ideal generator lattice twisted by
any unit harmonic and any bounded periodic coefficient in its residue coordinates. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePeriodicAngularVolume
open NumberField HBMTranslatedIdealCounting HBMTranslatedPrimitiveTriples HBMTranslatedSmallCRT
  HBMTranslatedHeckeEmbeddingChart HBMTranslatedHeckeSmoothBlocks
  HBMTranslatedHeckeRiemannCells HBMTranslatedHeckeLogOscillation HBMTranslatedHeckeArchCoordinates
open scoped Classical NNReal

variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

def angular (e : J.val≃ₗ[ℤ]Vec) (t : Fin (NumberField.Units.rank K)→ℝ) (F : Space→ℂ) (u : Space) :=
  F u*phase (angle (form e) (frequencies K t) u)

def mean (q : ℕ) [NeZero q] (w : (Fin 3→ZMod q)→ℂ) := (∑ r,w r)/(q:ℂ)^3

theorem volume (e : J.val≃ₗ[ℤ]Vec) (q : ℕ) [NeZero q] (w : (Fin 3→ZMod q)→ℂ) (un : ∀ r,‖w r‖≤1)
    (t : Fin (NumberField.Units.rank K)→ℝ) (F : Space→ℂ) {L δ : ℝ≥0}
    (dp : 0<δ) (lip : LipschitzWith L F) (amp : ∀ x,‖F x‖≤1)
    (support : ∀ x,F x≠0 → ∀ i,-1≤x i ∧ x i≤1)
    (away : ∀ x,F x≠0 → ∀ w,(δ:ℝ)≤‖form e w x‖) {Y : ℝ} (qy : (q:ℝ)≤Y) :
    ‖(∑' x : J.val,w (residue q (e x))*F (scaled Y (e x))*archValue t (x.val:K))-
      mean q w*(∫ u,angular e t F u)*(Y:ℂ)^3‖≤
      343*((L+(∑ w,‖frequencies K t w‖₊*size e w)/δ:ℝ≥0):ℝ)*q*Y^2 := by
  let G:=angular e t F
  have yp:=(show (0:ℝ)<q by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)).trans_le qy
  have gs (u) (ne : G u≠0) := support u (left_ne_zero_of_mul ne)
  have gl:=weighted (form e) (frequencies K t) (size e) (lipschitz e) dp F lip amp away
  have l:=HBMTranslatedHeckePeriodicVolume.volume q w un G gl gs qy
  rw [←e.toEquiv.tsum_eq (fun z => w (residue q z)*G (scaled Y z))] at l
  have id (x : J.val) : w (residue q (e x))*G (scaled Y (e x))=
      w (residue q (e x))*F (scaled Y (e x))*archValue t (x.val:K) := by
    unfold G angular;rw [actual_scaled e t yp,element,e.symm_apply_apply,mul_assoc]
  change ‖(∑' x : J.val,w (residue q (e x))*G (scaled Y (e x)))-_‖≤_ at l
  simp_rw [id] at l
  apply le_trans (le_of_eq ?_) l
  congr 2
  dsimp only [G]
  unfold mean
  push_cast;ring

#print axioms volume
end ThreeCubesResearch.HBMTranslatedHeckePeriodicAngularVolume
