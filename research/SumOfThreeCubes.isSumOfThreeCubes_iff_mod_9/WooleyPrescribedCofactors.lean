import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-! The two finite collision inequalities and the short-interval exponent
comparison used with Wooley's mixed sixth-moment bound. -/
namespace ThreeCubesResearch.WooleyPrescribedCofactors
open Finset

theorem collision {I : Type*} [DecidableEq I] (U F : Finset I) (w : I → ℕ) :
    (∑ i∈U ∩ F,w i)^2 ≤ F.card * ∑ i∈U,(w i)^2 := by
  have h := sq_sum_le_card_mul_sum_sq (s:=U ∩ F) (f:=w)
  exact h.trans (Nat.mul_le_mul (Finset.card_le_card (Finset.inter_subset_right))
    (Finset.sum_le_sum_of_subset Finset.inter_subset_left))

theorem surviving {I : Type*} [DecidableEq I] (U F : Finset I) (w : I → ℕ) :
    (∑ i∈U \ F,w i)^2 ≤ ((U \ F).filter (fun i => w i≠0)).card * ∑ i∈U,(w i)^2 := by
  let T := (U \ F).filter (fun i => w i≠0)
  have hzero : (∑ i∈T,w i)=∑ i∈U \ F,w i := by
    apply Finset.sum_subset (Finset.filter_subset _ _) ; intro i hi h
    simpa [T,hi] using h
  have h := sq_sum_le_card_mul_sum_sq (s:=T) (f:=w)
  rw [←hzero]
  exact h.trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset
    (Finset.Subset.trans (Finset.filter_subset _ _) Finset.sdiff_subset)))

theorem threshold (ν : ℝ) (h : (7+(0.24871567:ℝ))/3 < ν) :
    ∃ τ : ℝ, 0<τ ∧ τ<ν-2 ∧ (7+0.24871567-3*ν)/2+τ<0 ∧
      (4+0.24871567)/2-ν<0 := by
  refine ⟨min ((3*ν-7-0.24871567)/4) ((ν-2)/2),?_,?_,?_,?_⟩
  · apply lt_min <;> linarith
  · linarith [min_le_right ((3*ν-7-0.24871567)/4) ((ν-2)/2)]
  · linarith [min_le_left ((3*ν-7-0.24871567)/4) ((ν-2)/2)]
  · linarith

theorem squarefree_threshold (ν : ℝ) (h : (5+(0.24871567:ℝ))/2 < ν) :
    ∃ τ : ℝ, 0<τ ∧ τ<ν-2 ∧ (5+0.24871567-2*ν+τ)/2<0 ∧
      (4.5+0.24871567)/2-ν<0 := by
  refine ⟨min ((2*ν-5-0.24871567)/2) ((ν-2)/2),?_,?_,?_,?_⟩
  · apply lt_min <;> linarith
  · linarith [min_le_right ((2*ν-5-0.24871567)/2) ((ν-2)/2)]
  · linarith [min_le_left ((2*ν-5-0.24871567)/2) ((ν-2)/2)]
  · linarith

theorem factor_bounds :
    4.3 < (31:ℚ)*((7+0.24871567)/9-2/3) ∧
    4.3 < (21:ℚ)*((5+0.24871567)/6-2/3) ∧
    4.3 < (13:ℚ)/3 ∧ (4.2665:ℚ)<0.999*4.3 := by norm_num

end ThreeCubesResearch.WooleyPrescribedCofactors
#print axioms ThreeCubesResearch.WooleyPrescribedCofactors.collision
#print axioms ThreeCubesResearch.WooleyPrescribedCofactors.surviving
#print axioms ThreeCubesResearch.WooleyPrescribedCofactors.threshold

#print axioms ThreeCubesResearch.WooleyPrescribedCofactors.squarefree_threshold
#print axioms ThreeCubesResearch.WooleyPrescribedCofactors.factor_bounds
