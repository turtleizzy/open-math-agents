import HBMTranslatedHeckeEulerComparison
import HBMTranslatedHeckeClassCancellation

/-! For every nontrivial ordinary ideal-class character, the prime
ideals on which its value differs from one have divergent reciprocal
norm sum. The proof uses real-axis residues and finite Euler products. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedHeckePrimeDivergence
open Complex NumberField HBMTranslatedIdealCounting HBMTranslatedHeckeAbsolute
  HBMTranslatedHeckeEuler HBMTranslatedHeckePositivity HBMTranslatedHeckePhase
  HBMTranslatedHeckePoleBound HBMTranslatedHeckeUnitTwist HBMTranslatedHeckeWeight
  HBMTranslatedHeckeClassCancellation HBMTranslatedHeckeEulerComparison Filter Topology
open scoped nonZeroDivisors Classical
variable {K : Type*} [Field K] [NumberField K]

def primeWeight (χ : ClassGroup (𝓞 K)→*Phase) (P : PrimeIdeals K) : ℝ :=
  if χ (ClassGroup.mk0 P.val)=1 then 0 else (norm K P.val:ℝ)⁻¹

theorem principal {x : ℝ} (hx : 1<x) :
    productValue (imprimitive (⊤ : Ideal (𝓞 K)) 1) x=dedekindZeta K x := by
  rw [HBMTranslatedHeckeWeight.genuine _ _ (show 1<(x:ℂ).re from hx),zeta_eq hx,Complex.ofReal_tsum]
  apply tsum_congr;intro I
  simp only [weight,MonoidHom.mul_apply,amplitude,MonoidHom.coe_mk,OneHom.coe_mk,
    sup_top_eq,if_true,MonoidHom.one_apply,map_one,Circle.coe_one,one_mul,normWeight,
    ofReal_cpow (Nat.cast_nonneg _),ofReal_neg,ofReal_natCast]
  rfl

theorem exact_weight (χ : ClassGroup (𝓞 K)→*Phase) (P : PrimeIdeals K) :
    discrepancy (imprimitive ⊤ 1) (imprimitive ⊤ (χ.comp (ClassGroup.mk K))) P=primeWeight χ P := by
  simp only [discrepancy,imprimitive,sup_top_eq,if_true,MonoidHom.one_apply,map_one,
    Circle.coe_one,MonoidHom.comp_apply,ClassGroup.mk_mk0,primeWeight]
  congr 1
  apply propext
  constructor
  · intro h;apply unitCircle.injective;apply Subtype.ext;simpa only [map_one,Circle.coe_one] using h.symm
  · intro h;simp [h]

theorem divergent (χ : ClassGroup (𝓞 K)→*Phase) (hχ : χ≠1) :
    ¬Summable (primeWeight χ) := by
  intro h
  let a := imprimitive (⊤ : Ideal (𝓞 K)) 1
  let b := imprimitive (⊤ : Ideal (𝓞 K)) (χ.comp (ClassGroup.mk K))
  have hh : Summable (discrepancy a b) := h.congr (fun P => (exact_weight χ P).symm)
  let M := Real.exp (4*∑' P,discrepancy a b P)
  have z := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).norm
  have c := (cancellation χ hχ).norm.const_mul M
  have bound : ‖(dedekindZeta_residue K:ℂ)‖≤M*‖(0:ℂ)‖ := by
    apply le_of_tendsto_of_tendsto z c
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h1 : 1<x := hx
    rw [norm_mul,norm_mul,←principal h1,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact compare a b (omitted_norm _ _) (omitted_norm _ _) hh (show 1<(x:ℂ).re from h1)
  rw [norm_zero,mul_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (dedekindZeta_residue_pos K)] at bound
  exact (dedekindZeta_residue_pos K).not_ge bound

#print axioms divergent
end ThreeCubesResearch.HBMTranslatedHeckePrimeDivergence
