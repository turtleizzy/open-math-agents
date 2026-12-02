import HBMTranslatedIdealCounting
import Mathlib.Data.Nat.Log

/-! Harmonic sums of inverse ideal norms, from the linear count of ideals
and a finite subdivision by the dyadic size of the norm. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedIdealHarmonic
open Finset HBMTranslatedIdealCounting
variable (K : Type*) [Field K] [NumberField K]

theorem reciprocal (C : ℝ) (count : ∀ n : ℕ,(below K n).card≤C*n) (B : ℕ) :
    (∑ I ∈ below K B,1/(norm K I:ℝ))≤ 2*C*(Nat.log 2 B+1) := by
  let tag (I : NZ K) := Nat.log 2 (norm K I)
  have into (I) (hi : I∈below K B) : tag I∈range (Nat.log 2 B+1) :=
    mem_range.2 (Nat.lt_succ_of_le (Nat.log_mono_right ((mem_below I).1 hi)))
  rw [← sum_fiberwise_of_maps_to into]
  calc
    _ ≤ ∑ _j ∈ range (Nat.log 2 B+1),2*C := by
      apply sum_le_sum
      intro j _
      let sub := (below K B).filter fun I => tag I=j
      have upper : sub⊆below K (2^(j+1)) := by
        intro I hi
        apply (mem_below I).2
        rw [←(mem_filter.1 hi).2]
        exact (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le
      have each {I} (hi : I∈sub) : 2^j≤norm K I := by
        rw [←(mem_filter.1 hi).2]
        exact Nat.pow_log_le_self 2 (positive I).ne'
      calc
        _ ≤ ∑ _I ∈ sub,1/(2:ℝ)^j := by
          apply sum_le_sum
          intro I hi
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast each hi)
        _ = (sub.card:ℝ)/(2:ℝ)^j := by simp [div_eq_mul_inv]
        _ ≤ (C*(2:ℝ)^(j+1))/(2:ℝ)^j := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply (show (sub.card:ℝ)≤(below K (2^(j+1))).card by exact_mod_cast card_le_card upper).trans
          simpa using count (2^(j+1))
        _ = _ := by rw [pow_succ];field_simp
    _ = _ := by simp;ring

#print axioms reciprocal
end ThreeCubesResearch.HBMTranslatedIdealHarmonic
