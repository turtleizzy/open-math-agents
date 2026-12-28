import Mathlib

/-! A counting step for descent of Laurent triples by a cube root of unity.
After clearing the individual pole orders, the extra zero is at the origin. -/
namespace ThreeCubesResearch.ID.PellSparse

open Polynomial

variable {K : Type*} [Field K]

theorem wedge {k j l : ℕ} {ξ : K} (hu : ξ≠0)
    {S B : K[X]} (hj : k ≤ j) (hkj : 2*j+l=3*k)
    (hS : S.natDegree≤2*l) (hB : B.natDegree≤2*j)
    (R : Finset K) (h0 : 0∉R) (hc : 4*k≤R.card)
    (h : ∀ t ∈ R, eval t S * eval (ξ*t) B = eval t B * eval (ξ*t) S) :
    S * B.comp (C ξ * X) = B * S.comp (C ξ * X) := by
  classical
  rw [←sub_eq_zero]
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (insert 0 R)
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · simp only [eval_sub,eval_mul,eval_comp,eval_C,eval_X,mul_zero]
      ring
    · simpa [eval_comp,sub_eq_zero] using h t ht
  · rw [Finset.card_insert_of_notMem h0]
    refine lt_of_le_of_lt (natDegree_sub_le _ _) ?_
    apply max_lt
    · apply lt_of_le_of_lt natDegree_mul_le
      rw [natDegree_comp,natDegree_C_mul_X _ hu,mul_one]
      omega
    · apply lt_of_le_of_lt natDegree_mul_le
      rw [natDegree_comp,natDegree_C_mul_X _ hu,mul_one]
      omega

theorem agreement {x y X Y b c : K} (h : x+b*y=0) (H : X+b*Y=0) :
    (x+c*y)*Y = y*(X+c*Y) := by
  linear_combination Y*h - y*H

theorem cubes {x y X Y : K} (h : (x+y)*Y=y*(X+Y))
    (h1 : x^3+y^3=X^3+Y^3) (h0 : X^3+Y^3≠0) :
    x^3=X^3 ∧ y^3=Y^3 := by
  have ha : x*Y=X*y := by linear_combination h
  have hh := congrArg (fun t : K => t^3) ha
  change (x*Y)^3=(X*y)^3 at hh
  have hx : x^3=X^3 := by
    apply mul_left_cancel₀ h0
    linear_combination X^3*h1+hh
  exact ⟨hx,by linear_combination h1-hx⟩

#print axioms wedge
#print axioms cubes
end ThreeCubesResearch.ID.PellSparse
