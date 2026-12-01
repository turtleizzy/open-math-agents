import FourRepresentations
import SingletonUpper
import DensityQuantitativeStatement

/-!
# Quantitative exception bounds for the generalized heptagonal indices of A336431

Casting a nonnegative ordinary index to an integer preserves its heptagonal
value and practical summand. The finite generalized index set therefore
dominates the ordinary count used in the quantitative Somu–Tran estimate.
-/

namespace A336431
open OMA.S_oeis_a336431
open Filter Topology
open scoped Classical

private theorem heptagonal_value_of_nat (k : ℕ) :
    (Nat.polygonalNumber 7 k : ℤ) = (k:ℤ)*(5*k-3)/2 := by
  rw [← SomuTran.Density.ordinary_eq_polygonalNumber (s:=7) (by decide)]
  cases k with
  | zero => norm_num [SomuTran.Density.ordinary]
  | succ k =>
    unfold SomuTran.Density.ordinary
    norm_num only [Nat.reduceSub]
    rw [Int.natCast_ediv,Int.natCast_mul,Int.natCast_sub (by omega)]
    push_cast
    rfl

/-- The count from ordinary nonnegative indices embeds into the exact OEIS count. -/
theorem ordinary_count_le_heptagonal_indices (n : ℕ) :
    SomuTran.Density.SourceStatement.representationCount 7 n ≤ (heptagonalIndices n).ncard := by
  unfold SomuTran.Density.SourceStatement.representationCount
  apply Set.ncard_le_ncard_of_injOn (fun k : ℕ => (k:ℤ)) _ _ (finite_indices n)
  · rintro k ⟨p,hp,hpr,h⟩
    refine ⟨p,⟨hp,?_⟩,?_⟩
    · intro m hm
      exact hpr m hm
    · rw [← heptagonal_value_of_nat]
      exact_mod_cast h
  · intro a _ b _ hab
    change (a:ℤ) = b at hab
    exact_mod_cast hab

/-- The bound holds for all positive inputs through the inclusive cutoff, with
the actual ncard of the generalized integer-index set in the theorem. -/
theorem heptagonal_quantitative_multiplicity :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in atTop,
      (((Finset.Icc 1 X).filter fun n => ((heptagonalIndices n).ncard:ℝ) <
        Real.exp ((1/10000)*Real.log X / Real.log (Real.log X))).card:ℝ) ≤
          5*(X:ℝ)*Real.exp (-((Real.log X)^η)) := by
  obtain ⟨η,hη,h⟩ := SomuTran.Density.SourceStatement.quantitative_multiplicity (s:=7)
    (by decide) (by decide) (by decide)
  refine ⟨η,hη,?_⟩
  filter_upwards [h] with X hX
  apply le_trans _ hX
  apply Nat.cast_le.2
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hI,hsmall⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hI,
    lt_of_le_of_lt (Nat.cast_le (α:=ℝ).2 (ordinary_count_le_heptagonal_indices n)) hsmall⟩

/-- Stretched-exponential upper bound for failures of the exact positive-input
classification appearing in the first conjecture of A336431. -/
theorem conjectureOne_exception_count :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ X : ℕ in atTop,
      (((Finset.Icc 1 X).filter fun n => ¬(0 < (heptagonalIndices n).ncard ∧
        ((heptagonalIndices n).ncard = 1 ↔ n ∈ singletons))).card:ℝ) ≤
          5*(X:ℝ)*Real.exp (-((Real.log X)^η)) := by
  obtain ⟨η,hη,h⟩ := heptagonal_quantitative_multiplicity
  refine ⟨η,hη,?_⟩
  filter_upwards [h,eventually_ge_atTop 4] with X hX h4
  have hlo : 1 < Real.log X := by
    have hfour : 1 < Real.log 4 := by
      rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
      change (1:ℝ) < 2*Real.log 2
      linarith [Real.log_two_gt_d9]
    exact hfour.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast h4))
  have hthr : 1 < Real.exp ((1/10000)*Real.log X/Real.log (Real.log X)) :=
    Real.one_lt_exp_iff.2 (div_pos (by positivity) (Real.log_pos hlo))
  apply le_trans _ hX
  apply Nat.cast_le.2
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hI,hbad⟩ := Finset.mem_filter.mp hn
  refine Finset.mem_filter.mpr ⟨hI,?_⟩
  have hsmall : (heptagonalIndices n).ncard ≤ 1 := by
    by_contra! htwo
    have hnot : n ∉ singletons := fun hs => (not_le_of_gt htwo) (singleton_upper hs)
    exact hbad ⟨by omega, ⟨fun h => False.elim (by omega), fun h => False.elim (hnot h)⟩⟩
  exact lt_of_le_of_lt (by exact_mod_cast hsmall) hthr

end A336431

#print axioms A336431.ordinary_count_le_heptagonal_indices
#print axioms A336431.heptagonal_quantitative_multiplicity
#print axioms A336431.conjectureOne_exception_count
