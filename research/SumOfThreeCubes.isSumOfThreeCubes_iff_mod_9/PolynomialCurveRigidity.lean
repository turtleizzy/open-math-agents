import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-! A degree argument for polynomial curves on a nonzero diagonal cubic
level. Every tangent variation of bounded degree is pointwise dependent
with the derivative in the polynomial parameter. -/

namespace ThreeCubesResearch.PolynomialCurveRigidity
open Polynomial

theorem dependent_tangent {K : Type*} [Field K] [CharZero K]
    (x y z a b c : K[X]) {n : K} (hn : n≠0) (level : x^3+y^3+z^3=C n)
    (tangent : x^2*a+y^2*b+z^2*c=0) (dpos : 0<z.natDegree)
    (hx : x.natDegree≤z.natDegree) (hy : y.natDegree≤z.natDegree)
    (ha : a.natDegree≤z.natDegree) (hb : b.natDegree≤z.natDegree) :
    y.derivative*c-z.derivative*b=0 ∧ z.derivative*a-x.derivative*c=0 ∧
    x.derivative*b-y.derivative*a=0 := by
  have dx : x^2*x.derivative+y^2*y.derivative+z^2*z.derivative=0 := by
    have e := congrArg (derivative (R:=K)) level
    simp only [map_add,derivative_pow,derivative_C] at e
    norm_num at e
    simp only [map_ofNat] at e
    apply (mul_eq_zero.mp (show (3:K[X])*(x^2*x.derivative+y^2*y.derivative+z^2*z.derivative)=0 by
      linear_combination e)).resolve_left (by norm_num)
  let A := y.derivative*c-z.derivative*b
  let B := z.derivative*a-x.derivative*c
  let D := x.derivative*b-y.derivative*a
  have xa : z^2*A=x^2*D := by dsimp [A,D]; linear_combination y.derivative*tangent-b*dx
  have yb : z^2*B=y^2*D := by dsimp [B,D]; linear_combination a*dx-x.derivative*tangent
  let H := x*A+y*B+z*D
  have weight : z^2*H=C n*D := by dsimp [H]; linear_combination x*xa+y*yb+D*level
  have zn : z≠0 := by rintro rfl; simp at dpos
  have dn : D=0 := by
    by_contra nonzero
    have hn' : H≠0 := by
      intro q
      rw [q,mul_zero] at weight
      exact (mul_ne_zero (C_ne_zero.mpr hn) nonzero) weight.symm
    have hi := congrArg natDegree weight
    rw [natDegree_mul (pow_ne_zero _ zn) hn',natDegree_pow,natDegree_C_mul_of_isUnit hn.isUnit] at hi
    have p := natDegree_derivative_le x
    have q := natDegree_derivative_le y
    have r := natDegree_mul_le (p:=x.derivative) (q:=b)
    have s := natDegree_mul_le (p:=y.derivative) (q:=a)
    have low := natDegree_sub_le (x.derivative*b) (y.derivative*a)
    change D.natDegree≤_ at low
    omega
  rw [dn,mul_zero] at xa yb
  exact ⟨(mul_eq_zero.mp xa).resolve_left (pow_ne_zero _ zn),
    (mul_eq_zero.mp yb).resolve_left (pow_ne_zero _ zn),dn⟩

end ThreeCubesResearch.PolynomialCurveRigidity
