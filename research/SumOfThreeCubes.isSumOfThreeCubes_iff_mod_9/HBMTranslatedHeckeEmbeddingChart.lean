import HBMTranslatedHeckeArchCoordinates
import HBMTranslatedHeckeGeneratorSaving

/-! The real coefficient chart of an integral ideal recovers the
actual field embeddings, including a uniform Lipschitz norm. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeEmbeddingChart
open Complex NumberField NumberField.InfinitePlace Finset HBMTranslatedPrimitiveTriples
  HBMTranslatedIdealCounting HBMTranslatedHeckeSmoothBlocks HBMTranslatedHeckeUnitTwist
  HBMTranslatedHeckePhase HBMTranslatedHeckeArchCoordinates HBMTranslatedHeckeLogOscillation
open scoped nonZeroDivisors Classical NNReal
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

def element (e : J.val≃ₗ[ℤ]Vec) (v : Vec) : K := ((e.symm v).val:K)

def image (e : J.val≃ₗ[ℤ]Vec) (w : InfinitePlace K) : Vec→+ℂ :=
  w.embedding.toAddMonoidHom.comp ((algebraMap (𝓞 K) K).toAddMonoidHom.comp
    (J.val.subtype.toAddMonoidHom.comp e.symm.toAddMonoidHom))

def form (e : J.val≃ₗ[ℤ]Vec) (w : InfinitePlace K) (u : Fin 3→ℝ) : ℂ :=
  ∑ i,(u i:ℂ)*image e w (Pi.single i 1)

def size (e : J.val≃ₗ[ℤ]Vec) (w : InfinitePlace K) : ℝ≥0 :=
  ∑ i,‖image e w (Pi.single i 1)‖₊

theorem lipschitz (e : J.val≃ₗ[ℤ]Vec) (w : InfinitePlace K) : LipschitzWith (size e w) (form e w) := by
  apply LipschitzWith.of_dist_le_mul;intro u v
  rw [dist_eq_norm,form,form,←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  rw [size,NNReal.coe_sum,Finset.sum_mul]
  apply sum_le_sum;intro i _
  rw [←sub_mul,norm_mul,←ofReal_sub,norm_real,mul_comm,coe_nnnorm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (dist_pi_le_iff (f:=u) (g:=v) dist_nonneg).1 le_rfl i

theorem value (e : J.val≃ₗ[ℤ]Vec) (w : InfinitePlace K) (Y : ℝ) (v : Vec) :
    form e w (scaled Y v)=w.embedding (element e v)/(Y:ℂ) := by
  have decomp : v=∑ i,v i • Pi.single i (1:ℤ) := by ext j;simp [Pi.single_apply,Finset.sum_apply]
  have rep : image e w v=∑ i,(v i:ℂ)*image e w (Pi.single i 1) := by
    conv_lhs => rw [decomp,map_sum]
    apply sum_congr rfl;intro i _
    rw [(image e w).map_zsmul,zsmul_eq_mul]
  change _ = image e w v/(Y:ℂ)
  rw [rep,Finset.sum_div,form]
  apply sum_congr rfl;intro i _;simp [scaled];ring

def archValue (t : Fin (NumberField.Units.rank K)→ℝ) (a : K) : ℂ :=
  if h : a=0 then 1 else (unitCircle (arch K t (Units.mk0 a h)):Circle)

theorem actual_scaled (e : J.val≃ₗ[ℤ]Vec) (t : Fin (NumberField.Units.rank K)→ℝ)
    {Y : ℝ} (yp : 0<Y) (v : Vec) :
    phase (angle (form e) (frequencies K t) (scaled Y v))=archValue t (element e v) := by
  by_cases z : element e v=0
  · simp [archValue,z,angle,value,phase]
  · rw [archValue,dif_neg z,actual]
    apply congrArg phase
    have local_log (w : InfinitePlace K) :
        Real.log ‖form e w (scaled Y v)‖=Real.log (w (element e v))-Real.log Y := by
      rw [value,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos yp,w.norm_embedding_eq,
        Real.log_div ((map_ne_zero w).2 z) yp.ne']
    simp only [angle,local_log,mul_sub,sum_sub_distrib,←sum_mul,sum_zero,zero_mul,sub_zero]
    rfl

#print axioms actual_scaled
end ThreeCubesResearch.HBMTranslatedHeckeEmbeddingChart
