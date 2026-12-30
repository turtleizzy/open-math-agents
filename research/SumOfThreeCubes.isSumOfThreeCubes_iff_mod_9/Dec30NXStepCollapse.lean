import Dec30NXStepShape

/-! Evaluation on the prime subfield turns the derivative conditions into short polynomials. -/

namespace ThreeCubesResearch.NX
open Polynomial Finset Function

set_option maxHeartbeats 2000000

namespace Step

variable {F : Type*} [Field F] {a b p : ℕ} [CharP F p]

noncomputable def table (f : F[X]) (k l : ℕ) (c : Slot a b → F) : F[X] :=
  ∑ e, C (c e)*(X^e.2.val*jet f k e.1.val l)

theorem flat (j : ℕ) (p : ℕ) [CharP F p] : derivative (((X:F[X])^p)^j)=0 := by
  rw [derivative_pow,derivative_X_pow,CharP.cast_eq_zero F p]
  simp

theorem left_constant (g P : F[X]) (d : derivative P=0) (k : ℕ) :
    derivative^[k] (P*g)=P*derivative^[k] g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply',ih,derivative_mul,d,zero_mul,zero_add,iterate_succ_apply']

theorem zero_jet (p : ℕ) [CharP F p] (c : Slot a b → F) :
    derivative^[a] (shape p c)=0 := by
  rw [shape,iterate_derivative_sum]
  apply Finset.sum_eq_zero
  intro e _
  rw [iterate_derivative_C_mul,left_constant _ _ (flat _ _),iterate_derivative_eq_zero
    (by rw [natDegree_X_pow];exact e.1.isLt),mul_zero,mul_zero]

theorem collapse (f : F[X]) (k l : ℕ) (c : Slot a b → F) {x : F} (s : x^p=x) :
    f.eval x^l * (derivative^[l] (shape p c * f^k)).eval x =
      f.eval x^k * (table f k l c).eval x := by
  rw [shape,Finset.sum_mul,iterate_derivative_sum,eval_finsetSum,Finset.mul_sum,
    table,eval_finsetSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  have t := congrArg (Polynomial.eval x) (jet_id f _ (flat e.2.val p) k e.1.val l)
  simp only [eval_mul,eval_pow,eval_X,s] at t
  rw [mul_assoc,iterate_derivative_C_mul,eval_mul,eval_C,eval_mul,eval_C,eval_mul,eval_pow,eval_X]
  linear_combination c e*t

#print axioms zero_jet
#print axioms collapse

end Step

end ThreeCubesResearch.NX
