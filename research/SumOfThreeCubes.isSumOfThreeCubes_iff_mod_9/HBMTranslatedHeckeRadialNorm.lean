import HBMTranslatedHeckeRadialBody
import HBMTranslatedHeckeOrbitMass

/-! The smooth Minkowski body at a lattice generator is exactly a
radial weight of its associated ideal times its unit-orbit averaging
weight. The same result holds at every positive real dilation. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeRadialNorm
open NumberField NumberField.InfinitePlace NumberField.Units NumberField.mixedEmbedding
  HBMTranslatedIdealCounting HBMTranslatedPrimitiveTriples HBMTranslatedHeckeSmoothBlocks
  HBMTranslatedHeckeEmbeddingChart HBMTranslatedHeckeLogWindowBounds HBMTranslatedHeckeTentCutoff
  HBMTranslatedHeckeGeneratorOrbits HBMTranslatedHeckeOrbitMass HBMTranslatedHeckeUnitTwist
  HBMTranslatedHeckeRadialBody HBMTranslatedHeckeArchCoordinates HBMTranslatedHeckeUnitWindow Finset
open scoped Classical nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

theorem norm_span (x : Nonzero J) :
    ((HBMTranslatedIdealCounting.norm K J : ℝ)*HBMTranslatedIdealCounting.norm K (target J x).val)=
      mixedEmbedding.norm (mixedEmbedding K (x.val.val:K)) := by
  rw [←Nat.cast_mul]
  change ((Ideal.absNorm J.val*Ideal.absNorm (associatedIdeal J x).val:ℕ):ℝ)=_
  rw [←map_mul,show J.val*(associatedIdeal J x).val=Ideal.span {x.val.val} from congrArg Subtype.val (generated J x),
    Ideal.absNorm_span_singleton,Nat.cast_natAbs,←Rat.cast_intCast,Int.cast_abs,Algebra.coe_norm_int,norm_eq_norm]

theorem mean_const (b : ℝ) : average K (fun _ => b)=b := by
  change (∑ w : InfinitePlace K,(mult w:ℝ)*b)*(Module.finrank ℚ K:ℝ)⁻¹=b
  rw [←sum_mul,←Nat.cast_sum,InfinitePlace.sum_mult_eq]
  field_simp [Nat.cast_ne_zero.2 (Module.finrank_pos (R:=ℚ) (M:=K)).ne']

theorem comp_const (b : ℝ) : components K (fun _ => b)=0 := by
  have c : center K (fun _ => b)=0 := by
    ext w
    change (mult w.val:ℝ)*(b-average K (fun _ => b))=0
    rw [mean_const,sub_self,mul_zero]
  change ((basisUnitLattice K).ofZLatticeBasis ℝ _).equivFun (center K _)=0
  rw [c,map_zero]

def radial (Y : ℝ) (I : NZ K) : ℝ := tent (Real.log
  ((HBMTranslatedIdealCounting.norm K J:ℝ)*HBMTranslatedIdealCounting.norm K I)*(Module.finrank ℚ K:ℝ)⁻¹-Real.log Y)

theorem evaluate (e : J.val ≃ₗ[ℤ]Vec) {Y : ℝ} (yp : 0<Y) (x : Nonzero J) :
    cut K (logs e (scaled Y (e x.val)))=radial (J:=J) Y (target J x).val*mass J x := by
  let a := fieldUnit J x
  let V (w : InfinitePlace K) := Real.log (w (a:K))
  have vx : element e (e x.val)=(a:K) := by rw [element,e.symm_apply_apply];rfl
  have leq : logs e (scaled Y (e x.val))= V-fun _ => Real.log Y := by
    ext w
    rw [logs,value,vx,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos yp,w.norm_embedding_eq,
      Real.log_div ((map_ne_zero w).2 a.ne_zero) yp.ne']
    rfl
  have m : average K V = Real.log (mixedEmbedding.norm (mixedEmbedding K (a:K)))*(Module.finrank ℚ K:ℝ)⁻¹ := by
    rw [mixedEmbedding.norm_apply,Real.log_prod (fun w _ => pow_ne_zero _ (by rw [normAtPlace_apply];exact (map_ne_zero w).2 a.ne_zero))]
    simp only [normAtPlace_apply,Real.log_pow];rfl
  have c : components K V=coord K a := by
    funext i
    rw [coord,centered]
    rfl
  rw [cut,leq,map_sub,map_sub,mean_const,comp_const,sub_zero,c,m,show (a:K)=(x.val.val:K) from rfl,←norm_span x]
  rfl

#print axioms evaluate
end ThreeCubesResearch.HBMTranslatedHeckeRadialNorm
