import HBMTranslatedConeBalance
import HBMTranslatedTraceCross

/-! House and coordinate heights for arbitrary fixed rational bases of a
number field, including both trace charts used in the Type II geometry. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedTraceHeight
open Finset NumberField Module
open scoped Classical
variable {K : Type*} [Field K] [NumberField K]

theorem trace_bound (x : K) : ‖Algebra.trace ℚ K x‖≤(Module.finrank ℚ K:ℝ)*house x := by
  classical
  calc
    _ = ‖∑ σ : K→ₐ[ℚ]ℂ,σ x‖ := by rw [←trace_eq_sum_embeddings,←Rat.norm_cast_real,Real.norm_eq_abs,eq_ratCast,Complex.norm_ratCast]
    _ ≤ ∑ _σ : K→ₐ[ℚ]ℂ,house x := norm_sum_le_of_le _ (fun σ _ => norm_embedding_le_house x σ.toRingHom)
    _ = _ := by simp

/-- All the coordinates of α in any fixed basis are bounded explicitly by
the house using the dual trace basis. -/
theorem coordinate {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K) (x : K) (i : ι) :
    ‖b.repr x i‖≤(Module.finrank ℚ K:ℝ)*house (b.traceDual i)*house x := by
  have eq : b.repr x i=Algebra.trace ℚ K (x*b.traceDual i) := by
    have h := b.traceDual.traceDual_repr_apply x i
    rwa [b.traceDual_traceDual,Algebra.traceForm_apply] at h
  rw [eq]
  calc
    _ ≤ (Module.finrank ℚ K:ℝ)*house (x*b.traceDual i) := trace_bound _
    _ ≤ (Module.finrank ℚ K:ℝ)*(house x*house (b.traceDual i)) := mul_le_mul_of_nonneg_left (house_mul_le _ _) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- In the reverse direction the house is controlled by the largest basis
coordinate. This supplies the lower bound on at least one axis of β. -/
theorem reconstruct {ι : Type*} [Fintype ι] (b : Basis ι ℚ K) (x : K) (H : ℝ)
    (bound : ∀ i,‖b.repr x i‖≤H) : house x≤(∑ i,house (b i))*H := by
  have sum := b.sum_repr x
  calc
    _ = house (∑ i,(b.repr x i) • b i) := congrArg house sum.symm
    _ ≤ ∑ i,house ((b.repr x i) • b i) := house_sum_le_sum_house _ _
    _ ≤ ∑ i,house (b i)*H := by
      apply sum_le_sum
      intro i _
      rw [Algebra.smul_def]
      apply (house_mul_le _ _).trans
      have hq (q : ℚ) : house ((algebraMap ℚ K) q)≤‖q‖ := by
        rw [house]
        apply (pi_norm_le_iff_of_nonneg (norm_nonneg q)).2
        intro σ
        change ‖σ ((algebraMap ℚ K) q)‖≤‖q‖
        rw [eq_ratCast,map_ratCast,Complex.norm_ratCast,←Rat.norm_cast_real,Real.norm_eq_abs]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left ((hq _).trans (bound i)) (house_nonneg _)
    _ = _ := (sum_mul ..).symm

#print axioms trace_bound
#print axioms coordinate
#print axioms reconstruct
end ThreeCubesResearch.HBMTranslatedTraceHeight
