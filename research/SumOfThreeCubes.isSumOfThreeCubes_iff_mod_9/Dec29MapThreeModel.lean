import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Polynomial consequences of the affine model in characteristic three. -/
namespace ThreeCubesResearch.MapThree

open Polynomial

variable {K : Type*} [Field K] [CharP K 3]

variable {A B V J : Polynomial (K[X])}

/-- The error after substituting the new coordinates on the surface. -/
def Residue (A B V : Polynomial (K[X])) : Prop :=
    A^3 + B^3 + X*A*(V^2 - A^2*(C X)^2 + X*A*B) = 1

theorem substitution {R : Type*} [CommRing R] [CharP R 3]
    {u v t : R} (h : t^3 + u^2*t + u*v^2 = 1) (a b w : R) :
    (a*t+b)^3 + (u*a)^2*(a*t+b) + (u*a)*w^2 =
      a^3+b^3+u*a*(w^2-a^2*v^2+u*a*b) := by
  rw [add_pow_char _ _ 3]
  linear_combination a^3 * h

theorem dvd_X {R : Type*} [CommRing R] {P : R[X]} :
    X ∣ P ↔ eval 0 P = 0 := by
  rw [X_dvd_iff,coeff_zero_eq_eval_zero]

theorem Residue.lift (h : Residue A B V) :
    ∃ J : Polynomial (K[X]), 1-A-B=X*J ∧
      A*(V^2-A^2*(C X)^2+X*A*B)=X^2*J^3 := by
  have eq : (1-A-B)^3 = X*A*(V^2-A^2*(C X)^2+X*A*B) := by
    rw [sub_pow_char _ _ (p:=3), sub_pow_char _ _ (p:=3)]
    unfold Residue at h
    linear_combination -h
  have d : X ∣ 1-A-B := by
    apply dvd_X.mpr
    apply eq_zero_of_pow_eq_zero (n:=3)
    rw [← eval_pow,eq]
    simp
  obtain ⟨j,hj⟩ := d
  refine ⟨j,hj,?_⟩
  apply mul_left_cancel₀ (X_ne_zero (R:=K[X]))
  rw [hj] at eq
  linear_combination -eq

omit [CharP K 3] in
theorem axis_zero (h : 1-A-B=X*J) (ha : eval 0 A = 0) :
    eval 0 B = 1 := by
  have he := congrArg (eval (0:K[X])) h
  simp [ha] at he
  exact (sub_eq_zero.mp he).symm

#print axioms substitution
#print axioms Residue.lift
#print axioms axis_zero

end ThreeCubesResearch.MapThree
