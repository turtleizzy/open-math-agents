import HBMTranslatedHeckeNormChamber
import HBMTranslatedHeckeHalfOrbit

/-! Cancellation with the genuine archimedean twist on all positive-norm
generators of any integral ideal, including arbitrary finite parity. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePositiveSaving
open NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting HBMTranslatedHeckeClass
  HBMTranslatedPrimitiveTriples HBMTranslatedHeckeSmoothBlocks HBMTranslatedHeckeEmbeddingChart
  HBMTranslatedHeckeArchCoordinates HBMTranslatedHeckeGeneratorOrbits HBMTranslatedHeckeOrbitMass
  HBMTranslatedHeckeRadialNorm HBMTranslatedHeckeAngularSaving HBMTranslatedHeckeNormChamber
  HBMTranslatedHeckeHalfOrbit HBMTranslatedHeckeRadialSaving Finset
open scoped nonZeroDivisors Classical NNReal
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

theorem multiply {E : Type*} [PseudoMetricSpace E] {F G : E→ℂ} {L M : ℝ≥0} (lf : LipschitzWith L F)
    (lg : LipschitzWith M G) (bf : ∀ x,‖F x‖≤1) (bg : ∀ x,‖G x‖≤1) :
    LipschitzWith (L+M) (fun x => F x*G x) := by
  apply LipschitzWith.of_dist_le_mul;intro x y
  rw [dist_eq_norm,show F x*G x-F y*G y=(F x-F y)*G x+F y*(G x-G y) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,NNReal.coe_add,add_mul]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left (bg x) (norm_nonneg _)).trans (by simpa [dist_eq_norm] using lf.dist_le_mul x y)
  · exact (mul_le_mul_of_nonneg_right (bf y) (norm_nonneg _)).trans (by simpa [dist_eq_norm] using lg.dist_le_mul x y)

def positiveCoefficient (Y : ℝ) (x : J.val) : ℂ :=
  if h : x.val=0 then 0 else (radial (J:=J) Y (target J ⟨x,h⟩).val*positiveMass J ⟨x,h⟩:ℝ)

theorem saving (e : J.val ≃ₗ[ℤ]Vec) :
    ∃ (L δ : ℝ≥0) (D : ℝ),0<δ ∧ 1≤D ∧
    ∀ (q : ℕ) [NeZero q] (Y : ℝ) (_ : (q:ℝ)≤Y) (α : idealSet K J)
      (cop : (represented K J α).val⊔Ideal.span {(q:𝓞 K)}=⊤)
      (χ : MulChar ((𝓞 K)⧸Ideal.span {(q:𝓞 K)}) ℂ) (_ : χ≠1)
      (t : Fin (NumberField.Units.rank K)→ℝ),
    ‖∑' x : J.val,χ (scalar _ α cop x)*positiveCoefficient Y x*archValue t (x.val:K)‖≤
      216*((L+(∑ w,‖frequencies K t w‖₊*size e w)/δ:ℝ≥0):ℝ)*q*(D*Y)^2 := by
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
  intro q inst Y qy α cop χ nχ t
  have yp : 0<Y := (show (0:ℝ)<q by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)).trans_le qy
  have h := angular_saving q (D*Y) (qy.trans (by nlinarith)) e α cop χ nχ t G dp gl ga gs gw
  apply le_trans (le_of_eq ?_) h
  congr 1;apply tsum_congr;intro x;congr 2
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

#print axioms saving
end ThreeCubesResearch.HBMTranslatedHeckePositiveSaving
