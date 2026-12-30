import Dec30LFRecover

/-! The scalar polynomial in the contact value has degree twelve over every field. -/
namespace ThreeCubesResearch.LF

open scoped Classical
set_option maxHeartbeats 1800000

noncomputable section

variable {R : Type*} [CommRing R]


open Polynomial
open scoped Polynomial

/-- A monic polynomial in the scalar value of the plane. -/
def eqn (n a b c : R) : R[X] :=
  ((X^3-C (n*a^3+n*b^3+n*c^3))^2 -
    C (4*(n*a^3*(n*b^3)+n*b^3*(n*c^3)+n*c^3*(n*a^3))))^2
      - C (64*(n*a^3)*(n*b^3)*(n*c^3))*X^3

theorem eqn_eval (n a b c t : R) : (eqn n a b c).eval t=dual n t a b c := by
  simp only [eqn,eval_sub,eval_pow,eval_X,eval_C,eval_mul]
  unfold dual disc quad
  ring

theorem eqn_deriv (n a b c t : R) :
    (derivative (eqn n a b c)).eval t=3*den n t a b c := by
  simp [eqn,derivative_pow,derivative_mul,eval_mul]
  unfold den grad quad
  ring

theorem eqn_degree [IsDomain R] (n a b c : R) : (eqn n a b c).natDegree = 12 := by
  have first (s : R) : (X^3-C s).natDegree=3 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp),natDegree_X_pow]
  have next (s t : R) : ((X^3-C s)^2-C t).natDegree=6 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C,natDegree_pow,first];decide),
      natDegree_pow,first]
  have last (s t w : R) : (((X^3-C s)^2-C t)^2-C w*X^3).natDegree = 12 := by
    have h : (C w*X^3).natDegree ≤ 3 := by
      exact (natDegree_C_mul_le w (X^3)).trans (le_of_eq (natDegree_X_pow _))
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_pow,next];omega),
      natDegree_pow,next]
  exact last _ _ _

#print axioms eqn_eval
#print axioms eqn_deriv
#print axioms eqn_degree

end
end ThreeCubesResearch.LF
