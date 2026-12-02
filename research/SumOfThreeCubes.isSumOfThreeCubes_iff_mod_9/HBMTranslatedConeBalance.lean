import HBMTranslatedNormHeight
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne

/-! Uniform archimedean balance for genuine cubic-field fundamental cone
representatives, including nonprincipal ideal classes. This supplies
the conjugate size in the initial Type II reduction. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedConeBalance
open Finset NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting Bornology
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]

theorem cone_upper (K : Type*) [Field K] [NumberField K] (degree : Module.finrank ℚ K=3) :
    ∃ B : ℝ,1≤B ∧ ∀ x∈fundamentalCone K,‖x‖≤B*(mixedEmbedding.norm x)^(1/3:ℝ) := by
  obtain ⟨B,bnd⟩ := isBounded_iff_forall_norm_le.1 (isBounded_normLeOne K)
  refine ⟨max 1 B,le_max_left _ _,?_⟩
  intro x hx
  let W := (mixedEmbedding.norm x)^(1/3:ℝ)
  have hp := norm_pos_of_mem hx
  have wp : 0<W := Real.rpow_pos_of_pos hp _
  have w3 : W^3=mixedEmbedding.norm x := by dsimp only [W];rw [←Real.rpow_mul_natCast hp.le];norm_num
  have cone := smul_mem_of_mem hx (inv_ne_zero wp.ne')
  have one : mixedEmbedding.norm (W⁻¹ • x)≤1 := by
    rw [mixedEmbedding.norm_smul,degree,abs_of_pos (inv_pos.2 wp),inv_pow,←w3,inv_mul_cancel₀ (pow_ne_zero _ wp.ne')]
  have bound := (bnd _ (mem_normLeOne.2 ⟨cone,one⟩)).trans (le_max_right 1 B)
  rw [_root_.norm_smul,Real.norm_of_nonneg (inv_nonneg.2 wp.le),←div_eq_inv_mul] at bound
  exact (div_le_iff₀ wp).1 bound

theorem conjugate_upper {x : K} (hx : mixedEmbedding K x∈fundamentalCone K)
    (B : ℝ) (bound : ∀ v∈fundamentalCone K,‖v‖≤B*(mixedEmbedding.norm v)^(1/3:ℝ))
    (σ : K→+*ℂ) : ‖σ x‖≤B*(mixedEmbedding.norm (mixedEmbedding K x))^(1/3:ℝ) := by
  apply le_trans _ (bound _ hx)
  rw [norm_eq_sup'_normAtPlace]
  have b := le_sup' (f:=fun w => normAtPlace w (mixedEmbedding K x)) (mem_univ (InfinitePlace.mk σ))
  simpa only [normAtPlace_apply,InfinitePlace.apply] using b

theorem balanced (K : Type*) [Field K] [NumberField K] (degree : Module.finrank ℚ K=3) :
    ∃ C : ℝ,1≤C ∧ ∀ x : K,mixedEmbedding K x∈fundamentalCone K → ∀ σ : K→+*ℂ,
    let W := (mixedEmbedding.norm (mixedEmbedding K x))^(1/3:ℝ)
    W/C^2≤‖σ x‖ ∧ ‖σ x‖≤C*W := by
  obtain ⟨C,c1,Cbd⟩ := cone_upper K degree
  refine ⟨C,c1,?_⟩
  intro x hx σ
  let W := (mixedEmbedding.norm (mixedEmbedding K x))^(1/3:ℝ)
  have pos := norm_pos_of_mem hx
  have wp : 0<W := Real.rpow_pos_of_pos pos _
  have w3 : W^3=mixedEmbedding.norm (mixedEmbedding K x) := by
    dsimp only [W];rw [← Real.rpow_mul_natCast pos.le];norm_num
  have up (ρ : K→+*ℂ) := conjugate_upper hx C Cbd ρ
  have house_le : house x≤C*W := by
    rw [house]
    exact (pi_norm_le_iff_of_nonneg (by positivity : 0≤C*W)).2 up
  have n := norm_norm_le_norm_mul_house_pow x σ
  rw [degree] at n
  have norm : mixedEmbedding.norm (mixedEmbedding K x)=‖Algebra.norm ℚ x‖ := by
    rw [mixedEmbedding.norm_eq_norm,←Rat.norm_cast_real,Real.norm_eq_abs,Rat.cast_abs]
  have lower : W^3≤‖σ x‖*(C*W)^2 := (w3.trans norm).le.trans (n.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (house_nonneg _) house_le 2) (norm_nonneg _)))
  refine ⟨(div_le_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le c1))).2 ?_,up σ⟩
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos wp)).1
  nlinarith only [lower]

/-- Real archimedean bounds in terms of the absolute norms of the represented
ideal and its fixed inverse-class ideal. -/
theorem generators (K : Type*) [Field K] [NumberField K] (degree : Module.finrank ℚ K=3) :
    ∃ C : ℝ,1≤C ∧ ∀ (J : NZ K) (t : idealSet K J) (σ : K→+*ℂ),
    let W := ((HBMTranslatedIdealCounting.norm K J:ℝ)*HBMTranslatedIdealCounting.norm K (represented K J t))^(1/3:ℝ)
    W/C^2≤‖σ ((generator K J t).val:K)‖ ∧ ‖σ ((generator K J t).val:K)‖≤C*W := by
  obtain ⟨C,c1,b⟩ := balanced K degree
  refine ⟨C,c1,?_⟩
  intro J t σ
  have emb : mixedEmbedding K ((generator K J t).val:K)=t.val :=
    mixedEmbedding_preimageOfMemIntegerSet ((idealSetEquiv K J t).val)
  have cone : mixedEmbedding K ((generator K J t).val:K)∈fundamentalCone K := emb ▸ t.property.1
  have rel := congrArg Ideal.absNorm (represented_generator K J t)
  rw [map_mul,Ideal.absNorm_span_singleton] at rel
  have nr : mixedEmbedding.norm t.val=(HBMTranslatedIdealCounting.norm K J:ℝ)*HBMTranslatedIdealCounting.norm K (represented K J t) := by
    rw [←intNorm_idealSetEquiv_apply t,←Nat.cast_mul]
    exact_mod_cast rel.symm
  simpa only [emb,nr] using b _ cone σ

/-- A product on the binary plane has small conjugates. Dividing by the
balanced generator makes all conjugates of its cofactor small. -/
theorem cofactor {α β : K} {W C H : ℝ} (wp : 0<W) (cp : 0<C)
    (lower : ∀ σ : K→+*ℂ,W/C≤‖σ β‖) (plane : ∀ σ : K→+*ℂ,‖σ (α*β)‖≤H) :
    house α≤C*H/W := by
  have hp : 0≤H := (norm_nonneg _).trans (plane (Classical.arbitrary _))
  rw [house]
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0≤C*H/W)).2
  intro σ
  change ‖σ α‖≤C*H/W
  apply (le_div_iff₀ wp).2
  have h := plane σ
  rw [map_mul,norm_mul] at h
  have r := (mul_le_mul_of_nonneg_left (lower σ) (norm_nonneg (σ α))).trans h
  rw [←mul_div_assoc] at r
  have bnd := (div_le_iff₀ cp).1 r
  linarith

#print axioms cofactor
#print axioms generators
#print axioms balanced
end ThreeCubesResearch.HBMTranslatedConeBalance
