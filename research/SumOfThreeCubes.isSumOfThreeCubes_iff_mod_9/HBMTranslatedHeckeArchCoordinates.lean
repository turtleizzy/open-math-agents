import HBMTranslatedHeckeGenerator
import HBMTranslatedHeckeLogOscillation

/-! The genuine logarithmic unit twist is an ordinary linear
combination of the logarithms of the field's archimedean embeddings.
The matrix depends only on the number field and the chosen unit basis. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeArchCoordinates
open Complex Finset NumberField NumberField.Units NumberField.InfinitePlace
  NumberField.Units.dirichletUnitTheorem NumberField.mixedEmbedding
  HBMTranslatedHeckeUnitTwist HBMTranslatedHeckePhase HBMTranslatedHeckeLogOscillation
open scoped Classical
variable (K : Type*) [Field K] [NumberField K]

def center : (InfinitePlace K→ℝ)→ₗ[ℝ]logSpace K where
  toFun v p := mult p.val*(v p.val-(∑ w,(mult w:ℝ)*v w)*(Module.finrank ℚ K:ℝ)⁻¹)
  map_add' a b := by ext p;simp only [Pi.add_apply,mul_add,sum_add_distrib];ring
  map_smul' a v := by
    ext p;simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    rw [show (∑ w : InfinitePlace K,(mult w:ℝ)*(a*v w))=a*∑ w : InfinitePlace K,(mult w:ℝ)*v w by
      rw [mul_sum];apply sum_congr rfl;intro w _;ring]
    ring

theorem centered (x : Kˣ) :
    logMap (mixedEmbedding K (x:K))=center K (fun w => Real.log (w (x:K))) := by
  ext p
  rw [logMap_apply,normAtPlace_apply,mixedEmbedding.norm_apply,
    Real.log_prod (fun w _ => pow_ne_zero _ (by rw [normAtPlace_apply];exact ((map_ne_zero _).2 x.ne_zero)))]
  simp only [normAtPlace_apply,Real.log_pow];rfl

def coefficients (i : Fin (rank K)) (w : InfinitePlace K) : ℝ :=
  ((basisUnitLattice K).ofZLatticeBasis ℝ _).repr (center K (Pi.single w 1)) i

theorem expand (x : Kˣ) (i : Fin (rank K)) :
    coord K x i=∑ w : InfinitePlace K,Real.log (w (x:K))*coefficients K i w := by
  let v (w : InfinitePlace K) := Real.log (w (x:K))
  have dec : v=∑ w,v w • Pi.single w (1:ℝ) := by
    ext p;simp [Pi.single_apply,Finset.sum_apply]
  rw [coord,centered,show (fun w : InfinitePlace K => Real.log (w (x:K)))=v from rfl,dec,
    map_sum,map_sum,Finsupp.finsetSum_apply]
  apply sum_congr rfl;intro w _
  simp only [map_smul,Finsupp.coe_smul,Pi.smul_apply,smul_eq_mul,coefficients,v]

def frequencies (t : Fin (rank K)→ℝ) (w : InfinitePlace K) : ℝ :=
  2*Real.pi*∑ i,t i*coefficients K i w

theorem actual (t : Fin (rank K)→ℝ) (x : Kˣ) :
    ((unitCircle (arch K t x):Circle):ℂ)=
      phase (∑ w : InfinitePlace K,frequencies K t w*Real.log (w (x:K))) := by
  have eq : (2*Real.pi)*(∑ i,t i*coord K x i)=
      ∑ w : InfinitePlace K,frequencies K t w*Real.log (w (x:K)) := by
    simp_rw [expand,Finset.mul_sum,frequencies,Finset.mul_sum,Finset.sum_mul]
    rw [sum_comm]
    apply sum_congr rfl;intro w _;apply sum_congr rfl;intro i _;ring
  change (AddCircle.homeomorphCircle (T:=1) one_ne_zero ((∑ i,t i*coord K x i:ℝ):AddCircle (1:ℝ)):ℂ)=_
  rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,Circle.coe_exp,div_one,←eq]
  unfold phase;rw [mul_comm]

theorem sum_zero (t : Fin (rank K)→ℝ) : ∑ w,frequencies K t w=0 := by
  have zero : center K (fun _ => (1:ℝ))=0 := by
    ext w
    simp only [center,LinearMap.coe_mk,AddHom.coe_mk,mul_one,←Nat.cast_sum,InfinitePlace.sum_mult_eq]
    simp [Nat.cast_ne_zero.2 (Module.finrank_pos (R:=ℚ) (M:=K)).ne']
  have basis : (fun _ : InfinitePlace K => (1:ℝ))=∑ w : InfinitePlace K,Pi.single w (1:ℝ) := by
    ext p;simp [Pi.single_apply,Finset.sum_apply]
  have c (i : Fin (rank K)) : ∑ w,coefficients K i w=0 := by
    have Z := congrArg (fun z : logSpace K => ((basisUnitLattice K).ofZLatticeBasis ℝ _).repr z i) zero
    rw [basis,map_sum,map_sum,Finsupp.finsetSum_apply] at Z
    simpa [coefficients] using Z
  simp only [frequencies,←mul_sum]
  rw [sum_comm]
  simp only [←mul_sum,c,mul_zero,sum_const_zero]

#print axioms sum_zero
#print axioms actual
end ThreeCubesResearch.HBMTranslatedHeckeArchCoordinates
