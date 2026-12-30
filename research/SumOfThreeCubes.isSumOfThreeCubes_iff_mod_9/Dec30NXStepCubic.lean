import Dec30NXStepSimultaneous

/-! Distinct shifted cubics have disjoint zero sets, with multiplicity one or three. -/

namespace ThreeCubesResearch.NX
open Polynomial Finset Function

set_option maxHeartbeats 2000000

namespace Step

variable {F : Type*} [Field F] {N v w z : F}

noncomputable def test (N v : F) : F[X] := C (-4*3*v)*(X^3-C (N-v/4))

theorem test_degree (N v : F) : (test N v).natDegree≤3 := by
  exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_sub_C.le)

theorem test_ne (q : (4:F)≠0) (r : (3:F)≠0) (i : v≠0) (N : F) : test N v≠0 :=
  mul_ne_zero (C_ne_zero.mpr (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr q) r) i))
    (X_pow_sub_C_ne_zero (by decide) _)

theorem test_zero (q : (4:F)≠0) (r : (3:F)≠0) (i : v≠0) :
    (test N v).eval z=0 ↔ z^3=N-v/4 := by
  rw [test,eval_mul,eval_C,eval_sub,eval_pow,eval_X,eval_C,mul_eq_zero,sub_eq_zero]
  exact or_iff_right (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr q) r) i)

theorem test_eval (q : (4:F)≠0) (N v z : F) :
    (test N v).eval z=3*v*(4*(N-z^3)-v) := by
  rw [test,eval_mul,eval_C,eval_sub,eval_pow,eval_X,eval_C]
  field_simp
  ring

theorem test_odd (q : (4:F)≠0) (r : (3:F)≠0) (i : v≠0) (g : z^3=N-v/4) :
    Odd (rootMultiplicity z (test N v)) := by
  have n := test_ne q r i N
  unfold test at n ⊢
  rw [rootMultiplicity_mul n,rootMultiplicity_C,zero_add,←g]
  by_cases j : z=0
  · subst z
    rw [show (X^3-C ((0:F)^3))=(X-C (0:F))^3 by simp,rootMultiplicity_X_sub_C_pow]
    exact ⟨1,rfl⟩
  let f : F[X] := X^3-C (z^3)
  have b : f≠0 := X_pow_sub_C_ne_zero (by decide) _
  have h : f.IsRoot z := by simp [IsRoot,f]
  have t : ¬(derivative f).IsRoot z := by
    unfold IsRoot f
    rw [map_sub,derivative_C,sub_zero,derivative_X_pow,eval_mul,eval_C,eval_pow,eval_X]
    exact mul_ne_zero (by norm_num; exact r) (pow_ne_zero _ j)
  have e : rootMultiplicity z f≤1 := not_lt.mp (fun v => t
    ((one_lt_rootMultiplicity_iff_isRoot b).mp v).2)
  exact ⟨0,le_antisymm e ((rootMultiplicity_pos b).mpr h)⟩

#print axioms test_odd

end Step

end ThreeCubesResearch.NX
