import TwoPoleCubicTwists
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-! A cubic rotation on polynomials divided by the parameter singles out
exactly the powers divisible by three in their numerators. Compressing
those powers produces a polynomial representation of the linear target,
and such a representation constructs the rotating charts on every twist. -/
noncomputable section
namespace ThreeCubesResearch.TwoPolePolynomialTwist

open Polynomial

def Sparse (P : ℚ[X]) : Prop := ∀ j : ℕ, ¬3∣j → P.coeff j=0

theorem sparse_of_rotation {K : Type*} [Field K] [Algebra ℚ K] {z : K} (root : IsPrimitiveRoot z 3)
    (P : ℚ[X]) (rot : (P.map (algebraMap ℚ K)).comp (C z*X)=P.map (algebraMap ℚ K)) : Sparse P := by
  intro j nd
  have e := congrArg (fun f : K[X] => f.coeff j) rot
  simp only [comp_C_mul_X_coeff,coeff_map] at e
  by_contra h
  have hn : algebraMap ℚ K (P.coeff j)≠0 := (map_ne_zero (algebraMap ℚ K)).mpr h
  exact nd ((root.pow_eq_one_iff_dvd j).mp (mul_left_cancel₀ hn (by simpa only [mul_one] using e :
    algebraMap ℚ K (P.coeff j)*z^j=algebraMap ℚ K (P.coeff j)*1)))

theorem linear_of_sparse {P Q R : ℚ[X]} {n : ℚ} (nn : n≠0)
    (p : Sparse P) (q : Sparse Q) (r : Sparse R)
    (on : P^3+Q^3+R^3=C n*X^3) :
    ∃ A B D : ℚ[X], A^3+B^3+D^3=X := by
  apply TwoPoleCubicTwists.stable_linear n nn ![P,Q,R] on
  intro i
  fin_cases i
  · exact p
  · exact q
  · exact r

/-- A solution over the rationals yields a chart on each rational target by
dividing all three resulting numerators by the nonzero parameter. -/
theorem chart_of_linear {A B D : ℚ[X]} (id : A^3+B^3+D^3=X) (n : ℚ) :
    (A.comp (C n*X^3))^3+(B.comp (C n*X^3))^3+(D.comp (C n*X^3))^3=C n*X^3 := by
  simpa only [add_comp,pow_comp,X_comp] using congrArg (fun f : ℚ[X] => f.comp (C n*X^3)) id

theorem affine_of_linear {A B D : ℚ[X]} (id : A^3+B^3+D^3=X) (n t : ℚ) (tn : t≠0) :
    (A.eval (n*t^3)/t)^3+(B.eval (n*t^3)/t)^3+(D.eval (n*t^3)/t)^3=n := by
  have ev := congrArg (eval (n*t^3)) id
  simp only [eval_add,eval_pow,eval_X] at ev
  field_simp
  linear_combination ev

#print axioms sparse_of_rotation
#print axioms linear_of_sparse
#print axioms chart_of_linear
#print axioms affine_of_linear
end ThreeCubesResearch.TwoPolePolynomialTwist
