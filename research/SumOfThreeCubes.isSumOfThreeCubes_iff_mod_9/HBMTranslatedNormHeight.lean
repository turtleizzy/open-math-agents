import HBMTranslatedLocalIdealMoment
import Mathlib.NumberTheory.NumberField.House

/-! Cubic height bound for the genuine represented ideal in any fixed
integral coordinate chart. This discharges the norm-height hypothesis
in shifted-cube divisor moments. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedNormHeight
open Finset NumberField NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
  HBMTranslatedClassRepresentatives HBMTranslatedIdealCounting HBMTranslatedPrimitiveTriples
  HBMTranslatedLowClassEnergy
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]

theorem linear_house (f : Vec→+K) : ∃ C : ℝ,0≤C ∧ ∀ (v : Vec) (H : ℕ),
    (∀ i,(v i).natAbs≤H) → house (f v)≤C*H := by
  classical
  let B (i : Fin 3) := Pi.single (M:=fun _ : Fin 3 => ℤ) i 1
  let C := ∑ i,house (f (B i))
  refine ⟨C,sum_nonneg (fun i _ => house_nonneg _),?_⟩
  intro v H h
  have ex : v=∑ i,v i • B i := pi_eq_sum_univ' v
  calc
    _ = house (∑ i,(v i:K)*f (B i)) := by
      have e := congrArg f ex
      simp only [map_sum,map_zsmul] at e
      simp only [zsmul_eq_mul] at e
      rw [e]
    _ ≤ ∑ i,house ((v i:K)*f (B i)) := house_sum_le_sum_house _ _
    _ ≤ ∑ i,house (f (B i))*H := by
      apply sum_le_sum
      intro i _
      apply (house_mul_le _ _).trans
      rw [house_intCast,mul_comm]
      apply mul_le_mul_of_nonneg_left _ (house_nonneg _)
      simpa only [Nat.cast_natAbs,Int.cast_abs] using (Nat.cast_le.2 (h i) : ((v i).natAbs:ℝ)≤H)
    _ = _ := (sum_mul ..).symm

theorem arch_norm (degree : Module.finrank ℚ K=3) (a : 𝓞 K) :
    ((Algebra.norm ℤ a).natAbs:ℝ)≤(house (a:K))^3 := by
  let σ : K→+*ℂ := Classical.arbitrary _
  have e : ((Algebra.norm ℤ a).natAbs:ℝ)=‖Algebra.norm ℚ (a:K)‖ := by
    rw [←Algebra.coe_norm_int,←Rat.norm_cast_real,Real.norm_eq_abs,Rat.cast_intCast,
      Nat.cast_natAbs,Int.cast_abs]
  rw [e]
  have b := norm_norm_le_norm_mul_house_pow (a:K) σ
  rw [degree] at b
  apply b.trans ((mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ)
    (pow_nonneg (house_nonneg _) _)).trans_eq ?_)
  norm_num;ring

theorem height_bound (degree : Module.finrank ℚ K=3) (J : NZ K) (e : J.val≃ₗ[ℤ]Vec) :
    ∃ C : ℕ,∀ (t : idealSet K J) (H : ℕ), (∀ i,(coordinates e t i).natAbs≤H) →
    norm K (represented K J t)≤C*H^3 := by
  let F := ((algebraMap (𝓞 K) K).toAddMonoidHom.comp J.val.toAddSubgroup.subtype).comp e.symm.toAddMonoidHom
  obtain ⟨C,cp,b⟩ := linear_house F
  refine ⟨⌈C^3⌉₊,?_⟩
  intro t H h
  let a := generator K J t
  have w := b (coordinates e t) H h
  have fa : F (coordinates e t)=(a.val:K) := by
    change ((e.symm (e a)).val:K)=_;rw [e.symm_apply_apply]
  rw [fa] at w
  have relation := congrArg Ideal.absNorm (represented_generator K J t)
  rw [map_mul,Ideal.absNorm_span_singleton] at relation
  have le : norm K (represented K J t)≤(Algebra.norm ℤ a.val).natAbs := by
    rw [←relation]
    exact Nat.le_mul_of_pos_left _ (positive J)
  have nr : (norm K (represented K J t):ℝ)≤(⌈C^3⌉₊:ℝ)*(H:ℝ)^3 := by
    calc
      _ ≤ ((Algebra.norm ℤ a.val).natAbs:ℝ) := by exact_mod_cast le
      _ ≤ (house (a.val:K))^3 := arch_norm degree _
      _ ≤ (C*H)^3 := pow_le_pow_left₀ (house_nonneg _) w _
      _ ≤ _ := by rw [mul_pow];gcongr;exact Nat.le_ceil _
  exact_mod_cast nr

#print axioms height_bound
end ThreeCubesResearch.HBMTranslatedNormHeight
