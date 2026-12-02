import HBMTranslatedHeckeRadialSaving
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! The signed norm is an actual real polynomial on every integral
ideal coefficient chart. On a dilated generator it recovers its exact
signed field norm divided by the dilation to the field degree. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckeNormForm
open NumberField Finset HBMTranslatedIdealCounting HBMTranslatedPrimitiveTriples
  HBMTranslatedHeckeEmbeddingChart HBMTranslatedHeckeSmoothBlocks
open scoped Classical nonZeroDivisors NNReal
variable {K : Type*} [Field K] [NumberField K] {J : NZ K}

def row (e : J.val ≃ₗ[ℤ]Vec) (φ : K→ₐ[ℚ]ℂ) (u : Fin 3→ℝ) : ℂ :=
  ∑ i,(u i:ℂ)*φ (element e (Pi.single i 1))

def polynomial (e : J.val ≃ₗ[ℤ]Vec) (u : Fin 3→ℝ) : ℝ := (∏ φ : K→ₐ[ℚ]ℂ,row e φ u).re

theorem smooth (e : J.val ≃ₗ[ℤ]Vec) : ContDiff ℝ 1 (polynomial e) := by
  unfold polynomial row
  apply Complex.reCLM.contDiff.comp
  change ContDiff ℝ 1 (fun u : Fin 3→ℝ => ∏ φ : K→ₐ[ℚ]ℂ,∑ i,Complex.ofRealCLM (u i)*φ (element e (Pi.single i 1)))
  fun_prop

theorem on_cube (e : J.val ≃ₗ[ℤ]Vec) : ∃ L,LipschitzOnWith L (polynomial e) (Metric.closedBall 0 1) := by
  exact (smooth e).contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)

theorem row_value (e : J.val ≃ₗ[ℤ]Vec) (φ : K→ₐ[ℚ]ℂ) (Y : ℝ) (v : Vec) :
    row e φ (scaled Y v)=φ (element e v)/(Y:ℂ) := by
  let g : Vec→+ℂ := φ.toAddMonoidHom.comp ((algebraMap (𝓞 K) K).toAddMonoidHom.comp
    (J.val.subtype.toAddMonoidHom.comp e.symm.toAddMonoidHom))
  have decomp : v=∑ i,v i • Pi.single i (1:ℤ) := by ext j;simp [Pi.single_apply,Finset.sum_apply]
  have rep : g v=∑ i,(v i:ℂ)*g (Pi.single i 1) := by
    conv_lhs => rw [decomp,map_sum]
    apply sum_congr rfl;intro i _
    rw [g.map_zsmul,zsmul_eq_mul]
  change _=g v/(Y:ℂ)
  rw [rep,Finset.sum_div,row]
  apply sum_congr rfl;intro i _
  change (((v i:ℝ)/Y:ℝ):ℂ)*g (Pi.single i 1)=(v i:ℂ)*g (Pi.single i 1)/(Y:ℂ)
  push_cast;ring

theorem evaluate (e : J.val ≃ₗ[ℤ]Vec) (Y : ℝ) (x : J.val) :
    polynomial e (scaled Y (e x))=(Algebra.norm ℚ (x.val:K):ℝ)/Y^Module.finrank ℚ K := by
  have eng := Algebra.norm_eq_prod_embeddings ℚ ℂ (x.val:K)
  rw [polynomial]
  simp only [row_value,element,e.symm_apply_apply,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,
    AlgHom.card,←eng,eq_ratCast]
  change (((Algebra.norm ℚ (x.val:K):ℚ):ℂ)/(Y:ℂ)^Module.finrank ℚ K).re=_
  rw [←Complex.ofReal_pow,←Complex.ofReal_ratCast,←Complex.ofReal_div,Complex.ofReal_re]

#print axioms on_cube
#print axioms evaluate
end ThreeCubesResearch.HBMTranslatedHeckeNormForm
