import HBMTranslatedHeckePeriodicAngularVolume
import HBMTranslatedHeckePositiveSaving
import HBMTranslatedHeckeNormChamber
import HBMTranslatedHeckeHalfOrbit

/-! A common archimedean volume for every finite periodic restriction of a positive-generator count. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePositivePeriodicVolume
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting HBMTranslatedHeckeClass
  HBMTranslatedPrimitiveTriples HBMTranslatedHeckeSmoothBlocks HBMTranslatedHeckeEmbeddingChart
  HBMTranslatedHeckeArchCoordinates HBMTranslatedHeckeGeneratorOrbits HBMTranslatedHeckeOrbitMass
  HBMTranslatedHeckeRadialNorm HBMTranslatedHeckeAngularSaving HBMTranslatedHeckeNormChamber
  HBMTranslatedHeckeHalfOrbit HBMTranslatedHeckeRadialSaving HBMTranslatedHeckePositiveSaving Finset
open scoped nonZeroDivisors Classical NNReal
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

theorem volume (e : J.val ≃ₗ[ℤ]Vec) :
    ∃ (L δ : ℝ≥0) (D : ℝ),0<δ ∧ 1≤D ∧
    ∀ (t : Fin (NumberField.Units.rank K)→ℝ),∃ V : ℂ,
    ∀ (q : ℕ) [NeZero q] (w : (Fin 3→ZMod q)→ℂ) (_ : ∀ r,‖w r‖≤1) (Y : ℝ) (_ : (q:ℝ)≤Y),
    ‖(∑' x : J.val,w (HBMTranslatedSmallCRT.residue q (e x))*positiveCoefficient Y x*archValue t (x.val:K))-
      HBMTranslatedHeckePeriodicAngularVolume.mean q w*V*(Y:ℂ)^3‖≤
      343*((L+(∑ w,‖frequencies K t w‖₊*size e w)/δ:ℝ≥0):ℝ)*q*(D*Y)^2 := by
  obtain ⟨F,L,δ,D,dp,hd,fl,amp,sup,away,zero,vals⟩ := body_one e
  obtain ⟨M,ml⟩ := mask_lip e D
  let G (u : Fin 3→ℝ) : ℂ := F u*(mask e D u:ℂ)
  have ma (u : Fin 3→ℝ) : ‖(mask e D u:ℂ)‖≤1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (bounds e D u).1];exact (bounds e D u).2
  have mcl : LipschitzWith M (fun u => (mask e D u:ℂ)) := by
    rw [←one_mul M];exact Complex.isometry_ofReal.lipschitz.comp ml
  have gl := multiply fl mcl amp ma
  have ga (u : Fin 3→ℝ) : ‖G u‖≤1 := by
    change ‖F u*(mask e D u:ℂ)‖ ≤ 1
    rw [norm_mul];exact (mul_le_mul (amp u) (ma u) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have gs (u : Fin 3→ℝ) (nz : G u≠0) := sup u (left_ne_zero_of_mul nz)
  have gw (u : Fin 3→ℝ) (nz : G u≠0) := away u (left_ne_zero_of_mul nz)
  refine ⟨L+M,δ,D,dp,hd,?_⟩
  intro t
  let V : ℂ := (D:ℂ)^3*(∫ u,HBMTranslatedHeckePeriodicAngularVolume.angular e t G u)
  refine ⟨V,?_⟩
  intro q inst w un Y qy
  have yp : 0<Y := (show (0:ℝ)<q by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)).trans_le qy
  have h := HBMTranslatedHeckePeriodicAngularVolume.volume e q w un t G dp gl ga gs gw (qy.trans (by nlinarith : Y≤D*Y))
  have main : HBMTranslatedHeckePeriodicAngularVolume.mean q w*V*(Y:ℂ)^3=
      HBMTranslatedHeckePeriodicAngularVolume.mean q w*(∫ u,HBMTranslatedHeckePeriodicAngularVolume.angular e t G u)*((D*Y:ℝ):ℂ)^3 := by
    dsimp only [V];push_cast;ring
  rw [main]
  apply le_trans (le_of_eq ?_) h
  congr 2
  apply tsum_congr;intro x;congr 2
  by_cases z : x.val=0
  · have xz : x=0 := Subtype.ext z
    subst x
    have zs : scaled (D*Y) (0:Vec)=0 := by ext i;simp [scaled]
    simp [positiveCoefficient,G,zs,zero]
  · let a : Nonzero J := ⟨x,z⟩
    let u := scaled (D*Y) (e x)
    have gval : F u=(radial (J:=J) Y (target J a).val*mass J a:ℝ) := vals yp a
    rw [positiveCoefficient,dif_neg z]
    change (↑(radial (J:=J) Y (target J a).val*positiveMass J a):ℂ)=F u*↑(mask e D u)
    by_cases f : F u=0
    · have q0 : radial (J:=J) Y (target J a).val*mass J a=0 := Complex.ofReal_eq_zero.1 (gval.symm.trans f)
      rw [f,zero_mul,positiveMass];split_ifs <;> simp [q0]
    have nr : radial (J:=J) Y (target J a).val≠0 := by
      intro zr;apply f;rw [gval,zr,zero_mul,Complex.ofReal_zero]
    have m := exact_on_sources e yp (zero_lt_one.trans_le hd) a nr (sup _ f)
    change mask e D u=_ at m
    rw [gval,m,positiveMass];split_ifs <;> simp

#print axioms volume
end ThreeCubesResearch.HBMTranslatedHeckePositivePeriodicVolume
