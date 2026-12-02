import SquarefreeSieveGroupedWeight

/-! The exact-small-prime and grouped lower sieve majorized by the original survival indicator. -/
namespace ThreeCubesResearch.SquarefreeBonferroni
open Finset

theorem product_no_hits {α : Type*} [DecidableEq α] (P : Finset α) (hit : α→Bool) :
    (∏p∈P,(1-(if hit p then 1 else 0):ℝ))=(if ∀p∈P,hit p=false then 1 else 0) := by
  classical
  by_cases all : ∀p∈P,hit p=false
  · rw [if_pos all];exact prod_eq_one (fun p hp => by simp [all p hp])
  · rw [if_neg all];push Not at all;obtain ⟨p,hp,yes⟩ := all
    exact prod_eq_zero hp (by simp [yes])

private theorem single_survival {α : Type*} [DecidableEq α] (P : Finset α) (hit : α→Bool) :
    ((survived ((P.toList.filter hit).length):ℤ):ℝ)=∏p∈P,(1-(if hit p then 1 else 0):ℝ) := by
  rw [product_no_hits]
  have nil : (P.toList.filter hit).length=0 ↔ ∀p∈P,hit p=false := by simp [List.filter_eq_nil_iff]
  simp [survived,nil]

theorem extended_pointwise {α ι : Type*} [DecidableEq α] [DecidableEq ι] (J : Finset ι)
    (P : ι→Finset α) (disj : ∀i∈J,∀j∈J,i≠j → Disjoint (P i) (P j))
    (small : Finset α) (ds : Disjoint small (J.biUnion P)) (r : ι→ℕ) (hit : α→Bool) :
    evaluate (small∪J.biUnion P) (withSmall small (J.biUnion P) (blockWeight J P r))
      (fun p => if hit p then 1 else 0) ≤ if ∀p∈small∪J.biUnion P,hit p=false then 1 else 0 := by
  rw [eval_withSmall _ _ ds,←product_no_hits,prod_union ds]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun p _ => by cases hit p <;> norm_num))
  rw [prod_biUnion (fun i hi j hj => disj i hi j hj)]
  simpa only [single_survival] using weighted_pointwise J P disj r hit

theorem extended_abs {α ι : Type*} [DecidableEq α] [DecidableEq ι] (J : Finset ι)
    (P : ι→Finset α) (small : Finset α) (r : ι→ℕ) (t : Finset α) :
    |withSmall small (J.biUnion P) (blockWeight J P r) t|≤1 := by
  simp only [withSmall,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,blockWeight]
  exact SquarefreeSieveCoefficients.abs_le_one _ _ _

#print axioms extended_pointwise
#print axioms extended_abs
end ThreeCubesResearch.SquarefreeBonferroni
