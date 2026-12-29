import Dec29MapThreeModel

/-! For nonzero restriction of A, the map is an isomorphism on the marked affine line. -/
namespace ThreeCubesResearch.MapThree

open Polynomial

variable {K : Type*} [Field K] [CharP K 3]

variable {A B V J : Polynomial (K[X])}

omit [CharP K 3] in
theorem lift_sign
    (ha : eval 0 A ≠ 0)
    (hv : eval 0 V = eval 0 A * X)
    (h : A*(V^2-A^2*(C X)^2+X*A*B)=X^2*J^3) :
    eval 0 (eval 0 B) = 0 := by
  obtain ⟨S,hs⟩ := dvd_X.mpr (show eval 0 (V-A*C X) = 0 by simp [hv])
  rw [show V = X*S + A*C X by linear_combination hs] at h
  have hx : A*(X*S^2 + A*(2*S*C X + B))=X*J^3 := by
    apply mul_left_cancel₀ (X_ne_zero (R:=K[X]))
    linear_combination h
  have he := congrArg (eval (0:K[X])) hx
  simp only [eval_mul, eval_add, eval_pow, eval_X, zero_mul, zero_add] at he
  have hh := (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ha)).resolve_left ha
  have h0 := congrArg (eval (0:K)) hh
  simpa using h0

theorem Residue.good (h : Residue A B V) (ha : eval 0 A ≠ 0) :
    eval 0 (eval 0 A) = 1 ∧ eval 0 (eval 0 B) = 0 ∧
    (eval 0 V = eval 0 A * X ∨ eval 0 V = -(eval 0 A * X)) := by
  obtain ⟨j,hj,hx⟩ := h.lift
  have he := congrArg (eval (0:K[X])) hx
  simp at he
  have hh : eval 0 V ^ 2 = (eval 0 A * X)^2 := by
    rw [mul_pow]
    exact sub_eq_zero.mp (he.resolve_left ha)
  have hs := sq_eq_sq_iff_eq_or_eq_neg.mp hh
  have hb : eval 0 (eval 0 B) = 0 := by
    rcases hs with hpos | hneg
    · exact lift_sign ha hpos hx
    · have hn : eval 0 (-V) = eval 0 A * X := by simp [hneg]
      apply lift_sign (J:=j) ha hn
      rw [show (-V)^2=V^2 by ring]
      exact hx
  refine ⟨?_,hb,hs⟩
  have h1 := congrArg (eval (0:K[X])) hj
  have h2 := congrArg (eval (0:K)) h1
  symm
  apply sub_eq_zero.mp
  simpa [hb] using h2

#print axioms lift_sign
#print axioms Residue.good

end ThreeCubesResearch.MapThree
